from math import gcd, isqrt

def primes(n):
    return [p for p in range(3, n+1, 2)
            if all(p%d for d in range(3,isqrt(p)+1,2))]

def main():
    ps = primes(10000)
    bad = [(p,g) for p in ps if (g:=gcd((1<<p)-1,3**p-1)) != 1]
    assert len(ps)==1228 and len(bad)==111
    assert all(g%2 and g%(2*p)==1 for p,g in bad)
    print(len(ps),len(bad),len(ps)-len(bad))
    print(bad[:30])

if __name__ == "__main__":
    main()
