"""All 4-by-4 list systems with nonempty rows; exact pair-weight regression."""
from itertools import product

def count(x):
    return x.bit_count()

def hall(rows):
    for s in range(16):
        union = 0
        for i, row in enumerate(rows):
            if (s >> i) & 1:
                union |= row
        if count(s) > count(union):
            return False
    return True

def cert(rows):
    # 144 is divisible by every squared list size. Each row's pair table
    # is uniform independently on its two supported coordinates.
    min_deg = min(sum(bool(x & b) for x in rows) for b in (1,2,4,8))
    for s in range(16):
        k = count(s)
        if k > 2:
            continue
        pairs_in = pairs_touch = 0
        for row in rows:
            r, v = count(row), count(row & s)
            u = 144 // (r * r)
            pairs_in += u * v * v
            pairs_touch += u * (2 * r * v - v * v)
        if pairs_in > 144 * k or (k >= min_deg and pairs_touch < 144 * k):
            return False
    return True

def main():
    total = hits = witnesses = 0
    for rows in product(range(1, 16), repeat=4):
        total += 1
        h, c = hall(rows), cert(rows)
        hits += h
        witnesses += c
        if c and not h:
            raise RuntimeError(('false positive', rows))
    if (total, hits, witnesses) != (50625, 37823, 7299):
        raise RuntimeError((total, hits, witnesses))
    print(total, hits, witnesses)

if __name__ == "__main__":
    main()
