"""Draw a bounded window of a protocol trace as a message sequence."""

from html import escape


def sequence_graph(protocol, steps, index):
    """Return a standalone SVG for the zero-based step within its scenario."""
    step = steps[index]
    participants = [node["id"] for node in protocol["nodes"]]
    lane = {node: 80 + position * 160 for position, node in enumerate(participants)}
    description = "; ".join(f"{node}: {step['states'][node]}" for node in participants)
    parts = [
        '<svg class="diagram sequence" viewBox="0 0 640 260" role="img" '
        f'aria-label="{escape(step["event"] + ". " + description)}">',
    ]
    for node, x in lane.items():
        parts.extend([
            f'<line class="sequence-lane" x1="{x}" y1="48" x2="{x}" y2="212"/>',
            f'<circle class="sequence-participant" cx="{x}" cy="28" r="15"/>',
            f'<text class="sequence-name" x="{x}" y="34">{escape(node)}</text>',
        ])

    # Keep the current row readable as the trace grows. The transcript retains all rows.
    start = max(0, index - 2)
    for position in range(start, index + 1):
        y = 80 + (position - start) * 49
        event = steps[position]
        active = event.get("active")
        event_type = "current" if position == index else "prior"
        if not active:
            x = lane[participants[0]]
            parts.extend([
                f'<circle class="sequence-stroke {event_type}" cx="{x}" cy="{y}" r="5"/>',
                f'<text class="sequence-event sequence-timer {event_type}" x="{x + 12}" y="{y - 9}">'
                f'{escape(event["event"])}</text>',
            ])
            continue

        left, right = (lane[node] for node in active)
        direction = 1 if left < right else -1
        midpoint = (left + right) // 2
        lost = event.get("kind") == "drop"
        tip = midpoint if lost else right - direction * 8
        parts.append(
            f'<line class="sequence-stroke {event_type}{" lost" if lost else ""}" '
            f'x1="{left + direction * 6}" x2="{tip}" y1="{y}" y2="{y}"/>'
        )
        if lost:
            parts.append(
                f'<path class="sequence-stroke {event_type}" '
                f'd="M {tip - 5} {y - 5} l 10 10 m -10 0 l 10 -10"/>'
            )
        else:
            base = tip - direction * 9
            parts.append(
                f'<polygon class="sequence-tip {event_type}" '
                f'points="{tip},{y} {base},{y - 5} {base},{y + 5}"/>'
            )
        parts.append(
            f'<text class="sequence-event {event_type}" x="{midpoint}" y="{y - 11}" '
            f'text-anchor="middle">{escape(event["event"])}</text>'
        )

    for node, x in lane.items():
        status = step["states"][node]
        class_name = "sequence-status settled" if status in {"COMMIT", "ABORT"} else "sequence-status"
        parts.append(f'<text class="{class_name}" x="{x}" y="237">{escape(status)}</text>')
    parts.append("</svg>")
    return "".join(parts)
