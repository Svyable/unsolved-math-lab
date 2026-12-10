"""Fixed-seed, connected graph stress fixtures. Samples are not exhaustive or unique."""
import argparse
import random


def g6(adj):
    n = len(adj)
    bits = [(adj[i] >> j) & 1 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(63 + n) + ''.join(chr(63 + sum(x << (5 - i)
                    for i, x in enumerate(bits[k:k+6]))) for k in range(0,len(bits),6))


def samples(seed, batches):
    rng = random.Random(seed)
    for _ in range(batches):
        n = rng.randrange(11,17)
        kind = rng.randrange(4)
        adj = [0]*n

        def edge(i,j):
            adj[i] |= 1 << j
            adj[j] |= 1 << i

        if kind == 0:
            # Sparse-to-dense connected random graphs.
            for v in range(1,n):
                edge(v,rng.randrange(v))
            d = rng.randrange(5,85)
            for j in range(1,n):
                for i in range(j):
                    if rng.randrange(100) < d:
                        edge(i,j)
        else:
            # Clique or independent-set blowups of connected skeletons.
            k = rng.randrange(3, min(9,n))
            bags = [[i] for i in range(k)]
            for v in range(k,n):
                bags[rng.randrange(k)].append(v)
            skeleton = {(rng.randrange(j),j) for j in range(1,k)}
            for j in range(1,k):
                for i in range(j):
                    if rng.randrange(100) < (5 if kind == 1 else 22):
                        skeleton.add((i,j))
            for i,j in sorted(skeleton):
                for a in bags[i]:
                    for b in bags[j]:
                        edge(a,b)
            for bag in bags:
                if kind == 2 or (kind == 3 and rng.randrange(2)):
                    for j,b in enumerate(bag):
                        for a in bag[:j]:
                            edge(a,b)
        yield g6(adj)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed',type=int,default=381)
    p.add_argument('--batches',type=int,default=40000)
    a = p.parse_args()
    print('\n'.join(samples(a.seed,a.batches)))
