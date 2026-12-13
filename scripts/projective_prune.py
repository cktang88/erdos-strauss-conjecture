"""Use common-divisor identities before testing cross-row products."""

from collections import defaultdict

from projective_span import pairs, spans, square_class


def prune(cells, target, free=()):
    """Preserve membership of target. Keep both orientations of each relation."""
    rows = defaultdict(set)
    for t, side, a, b in cells:
        v = square_class(a*b) - set(free)
        if v:
            rows[t, side].add(v)
    if not rows:
        return set(), 0
    y = max(t for t, _ in rows)
    remaining = set()
    local_pivots = 0
    for (t, side), columns in rows.items():
        other = "direct" if side == "reciprocal" else "reciprocal"
        pivots = {}
        for column in columns:
            private = {q for q in column - target if 4*q > y-3
                       and (pow(t, -1, 4*q), other) not in rows}
            while private:
                q = max(private)
                if q not in pivots:
                    pivots[q] = column, private
                    break
                full, restricted = pivots[q]
                column = column ^ full
                private = private ^ restricted
            else:
                if column:
                    remaining.add(column)
        local_pivots += len(pivots)
    return remaining, local_pivots


def control():
    p = 14401
    target = frozenset([11])
    cells = list(pairs(p))
    for limit in (31, 319, 355, 359, max(t for t, *_ in cells)):
        sample = [cell for cell in cells if cell[0] <= limit]
        for free in (set(), {2, 3, 5, 7}):
            raw = {square_class(a*b) - free for _, _, a, b in sample}
            raw.discard(frozenset())
            cols, count = prune(sample, target, free)
            found = spans(cols, target)
            assert found == spans(raw, target) == (limit >= 359)
            print(limit, len(free), len(raw), count, len(cols), found)


if __name__ == "__main__":
    control()
