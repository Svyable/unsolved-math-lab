"""Replay lower-energy comparisons from integer inputs. No search dependencies."""
from pathlib import Path
from disk_windows import count, Q

def verify():
    lines = Path(__file__).with_name('chain_inputs.txt').read_text().splitlines()
    values = list(map(int, lines[0].split()))
    remaining = set(range(10, 301)) - {11, 13, 17, 19, 79}
    q = 10**6
    links = 0
    for line in lines[1:]:
        k, *indices = map(int, line.split())
        remaining.remove(k)
        a, b = 0, 1
        n = (k+1)//2
        for i in range(0, len(indices), 2):
            t, u = values[indices[i]], values[indices[i+1]]
            if not (0 < u < t and (b-a)*t <= k*b*q and
                    count(Q(t,q)) > k + count(Q(u,q))):
                raise ValueError((k,a,b,t,u))
            a, b = u, t
            links += 1
        if (n*(n+1)*(b-a))**2*b >= 16*k*k*a**3:
            raise ValueError(('angular',k))
    if remaining:
        raise ValueError(remaining)
    print('disk to angular chains', len(lines)-1, links, count.cache_info())

if __name__ == '__main__':
    verify()
