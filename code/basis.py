"""Exact solid-metric dimension and one minimum set on a mixed directed cycle.

The i-th letter is + for i -> i+1, - for i <- i+1, * for both (indices mod n).
Uses only the endpoint formula. No graph or optimization library is needed.
"""
import json
import sys


def basis(word):
    """Return a minimum set and the disjoint intervals certifying its size."""
    n = len(word)
    if n < 3 or any(c not in "+-*" for c in word):
        raise ValueError("expected at least three symbols from +, -, *")
    p = next(((i if c == "+" else (i + 1) % n)
              for i, c in enumerate(word) if c != "*"), 0)

    # R[d][u] is the longest initial segment in direction d walkable back to u.
    R = {1: [0] * n, -1: [0] * n}
    for u in range(n):
        for d, blocked in ((1, "+"), (-1, "-")):
            for t in range(1, n):
                edge = (u + t - 1 if d == 1 else u - t) % n
                if word[edge] == blocked:
                    break
                R[d][u] = t

    def radius(u, v, d):
        length = (d * (v - u)) % n
        backward = min(length, R[d][u])
        forward_start = max(0, length - R[-d][v])
        return min(backward, max(forward_start - 1, (length - 1) // 2))

    # Each record is (right, left, u, v). Break ties lexicographically.
    empty = (n, n, n, n)
    bucket = [empty] * n
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            plus = radius(u, v, 1)
            minus = radius(u, v, -1)
            left = (u - minus - p) % n
            right = left + minus + plus
            if 0 < left and right < n:
                bucket[left] = min(bucket[left], (right, left, u, v))

    # jump[i] corresponds to the minimum right endpoint with left > i.
    jump = [empty] * n
    for i in range(n - 2, -1, -1):
        jump[i] = min(jump[i + 1], bucket[i + 1])

    offsets = [0]
    packing = []
    while jump[offsets[-1]] != empty:
        right, left, u, v = jump[offsets[-1]]
        packing.append({"pair": [u, v], "interval": [left, right]})
        offsets.append(right)
    return {"beta": len(offsets), "p": p, "offsets": offsets,
            "S": [(p + t) % n for t in offsets], "packing": packing}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 -IB basis.py 'WORD'")
    print(json.dumps(basis(sys.argv[1]), separators=(",", ":")))
