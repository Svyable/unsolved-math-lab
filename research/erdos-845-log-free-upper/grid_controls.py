from itertools import combinations_with_replacement, product

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def sq(xs): return sum(x*x for x in xs)
def jumps(xs): return sum((a-b)**2 for a,b in zip(xs,xs[1:]))
def loss(xs): return len(xs)*sq(xs)-sum(xs)**2
def pair(xs): return sum((x-y)**2 for i,x in enumerate(xs) for y in xs[i+1:])

def main():
    bc=pc=gc=0
    for m in range(1,9):
        for vals in combinations_with_replacement(range(-3,5),m):
            xs=vals[::-1]
            require(pair(xs)==loss(xs), ('pair identity',xs))
            require(jumps(xs)<=(xs[0]-xs[-1])**2, ('range',xs))
            require(m*jumps(xs)<=2*loss(xs), ('energy',xs))
            bc+=1
    for m in range(1,5):
        blocks=[x[::-1] for x in combinations_with_replacement(range(-2,4),m)]
        for a,b in product(blocks,repeat=2):
            if a[-1]>=b[0]:
                require(sum(a)-sum(b)>=m*(a[-1]-b[0]), ('persistence',a,b)); pc+=1
            flat=a+b; new=(sum(a),sum(a),sum(b),sum(b))
            require(2*(loss(a)+loss(b))==2*m*sq(flat)-sq(new), ('scale',a,b))
            require(m*(jumps(a)+jumps(b))<=2*m*sq(flat)-sq(new), ('aggregate',a,b)); gc+=1
    require(3*jumps([0,1,0])>2*loss([0,1,0]),'monotonicity falsifier')
    require(sum([0,10])-sum([0,0])<2*(10-0),'persistence falsifier')
    require(2*jumps([1,0])==2*loss([1,0]),'sharp half constant')
    print(f'PASS: {bc} descending blocks; {pc} ordered block boundaries; {gc} aggregate transitions; 3 sharp/falsifier controls')
if __name__=='__main__': main()
