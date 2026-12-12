#!/usr/bin/env python3
"""Independent exact finite tests for the length-3N AP fingerprint.

This is NOT a proof of the global eight-point AP rigidity statement,
nor of the f_3(9)=9 universal matching variant.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError('Assertions disabled: do not run with -O')

def canonical(x,a,k):
    return (x//a+k)*a

def in_window(x,N,b):
    return x < b < x+3*N

def steps(B):
    b=set(B)
    return {y-x for x in b for y in b if y>x and y+(y-x) in b}

def divisor_neighborhood(x,N,a):
    return [b for b in range(x+1,x+3*N) if b%a==0]

baseline=third=boundary=0
for N in range(1,51):
    for x in (0,1,N-1,N,N+1,2*N+1,5*N):
        for a in range(1,N+1):
            for k in (1,2):
                b=canonical(x,a,k)
                assert in_window(x,N,b) and b%a==0
                assert b in divisor_neighborhood(x,N,a)
                baseline+=1
            t=canonical(x,a,3)
            assert (in_window(x,N,t) == (a<N or x%a>0))
            if in_window(x,N,t): third+=1
            else:
                assert a==N and x%N==0 and t==x+3*N
                boundary+=1
print('WINDOW PASS',baseline,'first-two multiples,',
      third,'third multiples,',boundary,'exact endpoint exclusions')

cover=0
for N in range(9,29):
    for x in (0,1,N,2*N+1):
        A=list(range(N-8,N+1))
        B=set()
        for a in A:
            B.update(divisor_neighborhood(x,N,a))
        fp=steps(B)
        assert all(a in fp for a in A if a<N or x%a>0)
        cover+=1
print('FINGERPRINT COVER PASS',cover,'nine-denominator exact neighborhoods')

W=(0,2,4,5,8,9,10,16)
supported=steps(W)
assert supported==set(range(1,9)),supported
assert 1 not in W and 1 in divisor_neighborhood(0,9,1)
print('SHARPNESS PASS eight-point B supports all steps 1..8,'
      'but does not cover full a=1 neighborhood')

# Falsifier-focused finite search, not a proof of the uniform bound.
maxsteps=0
best=None
sample=0
for small in combinations(range(1,23),7):
    B=(0,)+small
    s=len(steps(B))
    if s>maxsteps:
        maxsteps=s
        best=B
    sample+=1
assert maxsteps>=8 and best is not None
print('EXHAUSTIVE FINITE SCAN',sample,
      'translated eight-point sets in [0,22]: best distinct AP steps',
      maxsteps,'witness',best)
print('ALL PASS, global EightPointAPRigidity N remains unproved')
