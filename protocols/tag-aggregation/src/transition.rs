pub fn admits_child(open: bool, current: bool, waiting: bool, shape: bool) -> bool {
    open && current && waiting && shape
}
