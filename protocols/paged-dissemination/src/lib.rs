#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

pub mod transition;

pub const CAP: usize = 4;

#[derive(Clone, Copy)]
pub struct Manifest {
    pub version: u16,
    lengths: [u8; CAP],
    checksums: [u16; CAP],
    count: u8,
}

impl Manifest {
    pub fn new(version: u16, lengths: &[u8], checksums: &[u16]) -> Option<Self> {
        if version == 0
            || lengths.is_empty()
            || lengths.len() > CAP
            || lengths.len() != checksums.len()
            || lengths.iter().any(|&len| len == 0 || len as usize > CAP)
        {
            return None;
        }
        let count = lengths.len();
        let mut manifest = Self {
            version,
            lengths: [0; CAP],
            checksums: [0; CAP],
            count: count as u8,
        };
        manifest.lengths[..count].copy_from_slice(lengths);
        manifest.checksums[..count].copy_from_slice(checksums);
        Some(manifest)
    }

    pub fn lengths(&self) -> &[u8] {
        &self.lengths[..self.count as usize]
    }
    pub fn checksums(&self) -> &[u16] {
        &self.checksums[..self.count as usize]
    }
}

#[derive(Clone, Copy)]
pub enum Frame {
    Manifest(Manifest),
    Request {
        version: u16,
        page: u8,
        missing: u8,
    },
    Chunk {
        version: u16,
        page: u8,
        index: u8,
        byte: u8,
    },
}

impl Frame {
    fn encode(self, bytes: &mut [u8; 16]) -> &[u8] {
        match self {
            Self::Manifest(manifest) => {
                let [a, b] = manifest.version.to_le_bytes();
                bytes[..4].copy_from_slice(&[1, a, b, manifest.count]);
                for (i, (&length, &crc)) in manifest
                    .lengths()
                    .iter()
                    .zip(manifest.checksums())
                    .enumerate()
                {
                    let [lo, hi] = crc.to_le_bytes();
                    bytes[4 + i * 3..7 + i * 3].copy_from_slice(&[length, lo, hi]);
                }
                &bytes[..4 + 3 * manifest.count as usize]
            }
            Self::Request {
                version,
                page,
                missing,
            } => {
                let [a, b] = version.to_le_bytes();
                bytes[..5].copy_from_slice(&[2, a, b, page, missing]);
                &bytes[..5]
            }
            Self::Chunk {
                version,
                page,
                index,
                byte,
            } => {
                let [a, b] = version.to_le_bytes();
                bytes[..6].copy_from_slice(&[3, a, b, page, index, byte]);
                &bytes[..6]
            }
        }
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        match bytes {
            [1, a, b, count, entries @ ..]
                if (1..=CAP as u8).contains(count) && entries.len() == *count as usize * 3 =>
            {
                let mut lengths = [0; CAP];
                let mut crcs = [0; CAP];
                for (i, chunk) in entries.chunks_exact(3).enumerate() {
                    lengths[i] = chunk[0];
                    crcs[i] = u16::from_le_bytes([chunk[1], chunk[2]]);
                }
                Manifest::new(
                    u16::from_le_bytes([*a, *b]),
                    &lengths[..*count as usize],
                    &crcs[..*count as usize],
                )
                .map(Self::Manifest)
            }
            [2, a, b, page, missing] => Some(Self::Request {
                version: u16::from_le_bytes([*a, *b]),
                page: *page,
                missing: *missing,
            }),
            [3, a, b, page, index, byte] => Some(Self::Chunk {
                version: u16::from_le_bytes([*a, *b]),
                page: *page,
                index: *index,
                byte: *byte,
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Output {
    Broadcast(Frame),
    Send(NodeId, Frame),
    Page { version: u16, page: u8, valid: bool },
    Staged { version: u16, pages: u8 },
}

pub type Demo = PagedDissemination;

pub struct PagedDissemination {
    publisher: NodeId,
    source: bool,
    manifest: Option<Manifest>,
    bytes: [[u8; CAP]; CAP],
    present: [u8; CAP],
    pub validated: u8,
}

impl PagedDissemination {
    pub fn new(publisher: NodeId) -> Self {
        Self {
            publisher,
            source: false,
            manifest: None,
            bytes: [[0; CAP]; CAP],
            present: [0; CAP],
            validated: 0,
        }
    }

    pub fn source(publisher: NodeId, version: u16, pages: &[&[u8]]) -> Option<Self> {
        if pages.is_empty() || pages.len() > CAP {
            return None;
        }
        let mut source = Self::new(publisher);
        let mut lengths = [0; CAP];
        let mut checksums = [0; CAP];
        for (i, page) in pages.iter().enumerate() {
            if page.is_empty() || page.len() > CAP {
                return None;
            }
            source.bytes[i][..page.len()].copy_from_slice(page);
            lengths[i] = page.len() as u8;
            checksums[i] = transition::page_crc(page);
        }
        source.manifest =
            Manifest::new(version, &lengths[..pages.len()], &checksums[..pages.len()]);
        source.manifest?;
        source.source = true;
        source.validated = (1 << pages.len()) - 1;
        Some(source)
    }

    pub fn for_demo(id: NodeId) -> Self {
        if id == NodeId::A {
            Self::source(id, 1, &[b"RUST", b"LEAN"]).unwrap()
        } else {
            Self::new(NodeId::A)
        }
    }

    pub fn version(&self) -> u16 {
        self.manifest.map_or(0, |manifest| manifest.version)
    }

    pub fn staged(&self) -> bool {
        self.manifest
            .is_some_and(|manifest| transition::all_pages_ready(self.validated, manifest.count))
    }

    pub fn announce(&self) -> Option<Output> {
        self.source
            .then_some(Output::Broadcast(Frame::Manifest(self.manifest?)))
    }

    pub fn request(&self) -> Option<Output> {
        let manifest = self.manifest?;
        let page = (0..manifest.count).find(|&page| self.validated & (1 << page) == 0)?;
        let missing = ((1 << manifest.lengths[page as usize]) - 1) & !self.present[page as usize];
        Some(Output::Send(
            self.publisher,
            Frame::Request {
                version: manifest.version,
                page,
                missing,
            },
        ))
    }

    pub fn receive(&mut self, from: NodeId, frame: Frame) -> [Option<Output>; CAP] {
        let mut out = [None; CAP];
        if self.source {
            if let (
                Some(manifest),
                Frame::Request {
                    version,
                    page,
                    missing,
                },
            ) = (self.manifest, frame)
            {
                let page_index = page as usize;
                if version == manifest.version && page < manifest.count {
                    let length = manifest.lengths[page_index];
                    if missing > 0 && missing < 1 << length {
                        for index in 0..length {
                            if missing & (1 << index) != 0 {
                                let byte = self.bytes[page_index][index as usize];
                                out[index as usize] = Some(Output::Send(
                                    from,
                                    Frame::Chunk {
                                        version,
                                        page,
                                        index,
                                        byte,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
            return out;
        }
        if from != self.publisher {
            return out;
        }
        match frame {
            Frame::Manifest(manifest) if manifest.version > self.version() => {
                self.manifest = Some(manifest);
                self.present = [0; CAP];
                self.validated = 0;
            }
            Frame::Chunk {
                version,
                page,
                index,
                byte,
            } => {
                let Some(manifest) = self.manifest else {
                    return out;
                };
                if version != manifest.version
                    || page >= manifest.count
                    || self.validated & (1 << page) != 0
                {
                    return out;
                }
                let p = page as usize;
                let length = manifest.lengths[p];
                if index >= length || self.present[p] & (1 << index) != 0 {
                    return out;
                }
                self.bytes[p][index as usize] = byte;
                self.present[p] |= 1 << index;
                if self.present[p] != (1 << length) - 1 {
                    return out;
                }
                let actual = transition::page_crc(&self.bytes[p][..length as usize]);
                let valid =
                    transition::page_ready(self.present[p], length, actual, manifest.checksums[p]);
                out[0] = Some(Output::Page {
                    version,
                    page,
                    valid,
                });
                if valid {
                    self.validated |= 1 << page;
                    if self.staged() {
                        out[1] = Some(Output::Staged {
                            version,
                            pages: manifest.count,
                        });
                    }
                } else {
                    self.present[p] = 0;
                }
            }
            _ => {}
        }
        out
    }
}

fn emit_output(output: Output, emit: &mut dyn FnMut(Action<'_>)) {
    let mut bytes = [0; 16];
    match output {
        Output::Broadcast(frame) => emit(Action::Broadcast(frame.encode(&mut bytes))),
        Output::Send(to, frame) => emit(Action::Unicast {
            to,
            bytes: frame.encode(&mut bytes),
        }),
        Output::Page {
            version,
            page,
            valid,
        } => emit(Action::Report(format_args!(
            "version {version} page {page}: valid={valid}"
        ))),
        Output::Staged { version, pages } => emit(Action::Report(format_args!(
            "staged version {version} with {pages} pages"
        ))),
    }
}

impl Protocol for PagedDissemination {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        let after_ms = if self.source { 1000 } else { 200 };
        match event {
            Event::Start => emit(Action::SetTimer { after_ms, id: 0 }),
            Event::Timer(0) => {
                if let Some(out) = self.announce().or_else(|| self.request()) {
                    emit_output(out, emit);
                }
                emit(Action::SetTimer { after_ms, id: 0 });
            }
            Event::Receive { from, bytes } => {
                if let Some(frame) = Frame::decode(bytes) {
                    for out in self.receive(from, frame).into_iter().flatten() {
                        emit_output(out, emit);
                    }
                }
            }
            _ => {}
        }
    }
}
