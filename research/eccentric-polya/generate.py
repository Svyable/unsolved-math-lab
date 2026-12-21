"""Generate strict quadratic form proofs from disk moments using SymPy."""
from math import factorial as f, comb
from pathlib import Path
import sympy as s

r,d,X,Y=s.symbols('r d X Y')
R=X**2+Y**2
even=[1,X,X**2-Y**2,X*(X**2-3*Y**2)*(2-R)]
odd=[Y,X*Y,Y*(3*X**2-Y**2)*(2-R)]

def avg(g,radius,z):
    def moment(i,j):
        if i%2 or j%2:
            return 0
        a,b=i//2,j//2
        return s.Rational(f(i)*f(j),4**(a+b)*f(a)*f(b)*f(a+b+1))*radius**(i+j+2)
    return sum(v*moment(*ij) for ij,v in s.Poly(g.subs(X,X+z),X,Y).terms())

def gram(v,k):
    def entry(i,j):
        a,b=v[i],v[j]
        p=4*k*a*b-(1-r*r)*sum(s.diff(a,t)*s.diff(b,t) for t in [X,Y])
        return s.expand(30*(avg(p,1,0)-avg(p,r,d)))
    return s.Matrix(len(v),len(v),entry)

def lean(e):
    return str(e).replace('**','^')

def cert(D,name):
    # Homogenize in r,1-r and d²,(1-r)²-d².
    P=s.Poly(D,r,d)
    n,m=int(P.total_degree()),int(P.degree(d))//2
    B=[[0]*(n+1) for _ in range(m+1)]
    for (i,j),c in P.terms():
        assert j%2==0 and c.is_Integer
        for a in range(i,n-j+1):
            for b in range(j//2,m+1):
                B[b][a]+=int(c)*comb(n-i-j,a-i)*comb(m-j//2,b-j//2)
    const=B[0][0]
    assert const>0
    terms=[f'{const}*(1-r)^{n+2*m}']
    for b,row in enumerate(B):
        assert row[0]==const*comb(m,b) and min(row)>=0
        body=' + '.join(f'{v}*r^{a}*(1-r)^{n-a}' for a,v in enumerate(row) if a and v)
        if body:
            terms.append(f'(d^2)^{b}*((1-r)^2-d^2)^{m-b}*({body})')
    emit(f'''theorem {name} (h : Hole r d) : 0 < {lean(D)} := by
  have hr := h.pos
  have hs : 0 < 1-r := sub_pos.mpr h.small
  have ht : 0 ≤ (1-r)^2-d^2 := sub_nonneg.mpr h.inside
  have hscale : 0 ≤ (1-r)^{2*m} := by positivity
  apply pos_of_mul_pos_right _ hscale
  calc
    0 < '''+' +\n        '.join(terms)+''' := by positivity
    _ = _ := by ring
''')

def prove(v,k,name):
    H=gram(v,k)
    n=len(v)
    letters='pqsuvwijlm'
    args=[]
    for col in range(n):
        for row in range(col+1):
            ident=name+letters[len(args)]
            emit(f'def {ident} (r d : ℝ) := {lean(H[row,col])}')
            args.append(f'({ident} r d)')
    forms=[args[0],args[0]+'*'+args[2]+'-'+args[1]+'^2','det3 '+' '.join(args[:6])]
    if n==4:
        forms.append('det4 '+' '.join(args))
    for j,form in enumerate(forms,1):
        tag=name+'Minor'+str(j)
        D=H[:j,:j].det(method='domain-ge').expand()
        cert(D,tag+'Sign')
        emit(f'theorem {tag} (h : Hole r d) : 0 < {form} := by')
        if j==1:
            emit(f'  exact {tag}Sign h')
        else:
            emit('  calc')
            emit(f'    0 < {lean(D)} := {tag}Sign h')
            emit('    _ = _ := by unfold '+(f'det{j} ' if j>2 else '')+
                 ' '.join(name+c for c in letters[:j*(j+1)//2])+'; ring\n')
    xs='abce'[:n]
    vs=' '.join(xs)
    hn=' ∨ '.join(c+' ≠ 0' for c in xs)
    form=' + '.join(f'{args[j*(j+1)//2+i]}*{xs[i]}^2' if i==j else
        f'2*{args[j*(j+1)//2+i]}*{xs[i]}*{xs[j]}' for j in range(n) for i in range(j+1))
    emit(f'def {name} (r d {vs} : ℝ) :=\n  {form}')
    emit(f'theorem {name}Pos (h : Hole r d) ({vs} : ℝ) (hn : {hn}) :\n    0 < {name} r d {vs} := by')
    emit(f'  exact block{n} '+' '.join(f'({name}Minor{j} h)' for j in range(1,n+1))+f' {vs} hn\n')

lines=[Path(__file__).with_name('Blocks.lean.in').read_text()]
emit=lines.append
for k in (5,6):
    prove(even[:k-2],k,'even'+str(k))
    prove(odd,k,'odd'+str(k))

    args='a b c' if k==5 else 'a b c e'
    nz=' ∨ '.join(x+' ≠ 0' for x in args.split())
    title='sixModeCertificate' if k==5 else 'sevenModeCertificate'
    clean='hz.1, hz.2.1, hz.2.2' if k==5 else 'hz.1, hz.2.1, hz.2.2.1, hz.2.2.2'
    emit(f"""
theorem {title} (h : Hole r d) ({args} x y z : ℝ)
    (hn : ({nz}) ∨ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)) :
    0 < even{k} r d {args} + odd{k} r d x y z := by
  by_cases hz : {nz}
  · have he := even{k}Pos h {args} hz
    by_cases ho : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
    · exact add_pos he (odd{k}Pos h x y z ho)
    · simp at ho
      simpa [odd{k}, ho.1, ho.2.1, ho.2.2] using he
  · have ho := odd{k}Pos h x y z (hn.resolve_left hz)
    simp at hz
    simpa [even{k}, {clean}] using ho
""")
emit("""end EccentricPolya
#print axioms EccentricPolya.sixModeCertificate
#print axioms EccentricPolya.sevenModeCertificate
""")
print('\n'.join(lines),end='')
