"""Independent replay: subset cuts vs enumerated assignments, no assertions."""
from itertools import product
from functools import lru_cache

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def cut_deficiency(neighbors):
    n = len(neighbors)
    result = 0
    for mask in range(1 << n):
        union = 0
        for i, eligible in enumerate(neighbors):
            if mask & (1 << i):
                union |= eligible
        result = max(result, mask.bit_count() - union.bit_count())
    return result

def matching_deficiency(neighbors):
    @lru_cache(None)
    def rec(i, used):
        if i == len(neighbors):
            return 0
        best = rec(i + 1, used)
        avail = neighbors[i] & ~used
        while avail:
            bit = avail & -avail
            avail -= bit
            best = max(best, 1 + rec(i + 1, used | bit))
        return best
    return len(neighbors) - rec(0, 0)

def main():
    count = 0
    for n in range(5):
        for slots in range(4):
            for graph in product(range(1 << slots), repeat=n):
                d = cut_deficiency(graph)
                require(d == matching_deficiency(graph), (graph, d))
                count += 1
    require(cut_deficiency([1, 1, 6]) == 1, 'proper cut positive')
    require(cut_deficiency([1, 2, 4]) == 0, 'perfect matching')
    require(cut_deficiency([]) == 0 and cut_deficiency([0, 0]) == 2,
            'empty boundaries')
    require(cut_deficiency([63] * 6) == 0, 'split control')
    best = min(sum(max(0, 2 * assignment.count(j) - 3) for j in range(2))
               for assignment in product(range(2), repeat=3))
    require(best == 1, 'indivisible falsifier')
    print(f'PASS {count} exhaustive unit graphs; proper-cut, empty, split/indivisible controls')

if __name__ == '__main__':
    main()
