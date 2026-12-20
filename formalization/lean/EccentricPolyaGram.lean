namespace EccentricPolya.Trial
structure Cell where
  k : Nat
  l : Nat
  h : Nat
  a : Nat
  b : Nat

structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq

def q : Nat := 200000
def den : Nat := 5624043567677125526551547131200
def unit : Nat := den * q^70
def target : Nat := unit*q*q*2^44

def series (i j c r : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | n+1, t, x => x + series i j c r n (t+1)
      (x*(i-t)*(j-t)*r*r / ((t+1)*(t+2)*c*c))

def moment (i j c r : Nat) : Z :=
  ⟨if i = j then unit/(i+1) else 0,
    series i j c r (min i j) 0 (den*q^(68-i-j)*c^(i+j)*r*r)⟩

def raw (s : Cell) (a b x y : Nat) : Z :=
  let M := moment (a+y) (b+x) (s.a+s.b) (2*s.h+s.b-s.a)
  let E := moment (a+y-1) (b+x-1) (s.a+s.b) (2*s.l+s.a-s.b)
  let A := 4*s.k*q*q
  let B := 2*(q*q-4*s.l*s.l)*(a*x+b*y)
  ⟨A*M.p+B*E.n,A*M.n+B*E.p⟩

def mon (k o i : Nat) : Nat × Nat :=
  let d := if k = 79 then 3 else 2
  (i/d+o+i%d,i%d)

def gram (s : Cell) (o i j : Nat) : Z :=
  let (a,b) := mon s.k o i
  let (x,y) := mon s.k o j
  let U := raw s a b x y
  let V := raw s a b y x
  if o = 0 then ⟨U.p+V.p,U.n+V.n⟩ else ⟨U.p+V.n,U.n+V.p⟩

def dim (k o : Nat) :=
  ((if k = 79 then 30 else (k+1)/2) + 1 - o) * (if k = 79 then 3 else 2)

def gramRow (s : Cell) (o i : Nat) : List Z :=
  (List.range (dim s.k o)).map fun j =>
    let z := gram s o i j
    -- Equal offsets keep the represented difference and diversify low bits.
    let off := i * 100 + j + 1
    ⟨z.p-z.n+off,z.n-z.p+off⟩

def matrix (s : Cell) (o : Nat) : List (List Z) :=
  (List.range (dim s.k o)).map (gramRow s o)

def dot : List Z → List Z → Z
  | x::xs,y::ys =>
    let z := dot xs ys
    ⟨x.p*y.p+x.n*y.n+z.p,x.n*y.p+x.p*y.n+z.n⟩
  | _,_ => ⟨0,0⟩

abbrev Block := List (List Z)
def entry (G : Block) (v w : List Z) :=
  dot (G.map fun row => dot row v) w

def close (n i j : Nat) (e : Z) : Bool :=
  let b := e.n + (if i = j then target else 0)
  decide (n * ((e.p-b)+(b-e.p)) < target)

def checkRow (G : Block) (vs : Block) (i : Nat) (v : List Z) : Bool :=
  decide (v.length = G.length) &&
    vs.zipIdx.all fun (w,j) => close vs.length i j (entry G v w)

def check (G vs : Block) : Bool :=
  vs.zipIdx.all fun (v,i) => checkRow G vs i v

theorem gc {x y : List Z} {l r : Block} (h : x = y) (g : l = r) :
    x::l = y::r := by rw [h,g]

theorem ac {f : List Z × Nat → Bool} {x : List Z × Nat} {xs : List (List Z × Nat)}
    (hx : f x = true) (ht : xs.all f = true) : (x::xs).all f = true := by
  simp [hx,ht]

end EccentricPolya.Trial

