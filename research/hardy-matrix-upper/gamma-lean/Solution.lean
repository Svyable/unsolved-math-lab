module

public import Init

@[expose] public section

namespace HardyGamma

/-- Numerator of the secant upper bound with denominator `D^2`. -/
def secantNum (D mh qh : Nat) : Nat :=
  D^2 + 4*D*(mh+qh) + 4*(mh^2+mh*qh+qh^2)

/-- Numerator of the normalizer lower bound with denominator `D^3`. -/
def normalizerNum (R D ml ql : Nat) : Nat :=
  max (D*(D+2*ql)^2) (R*ml*(D+2*ml)^2)

/-- Cleared-denominator strict inequality for one rectangle. -/
def RectBound (R dim K i j : Nat) : Prop :=
  let D := R*dim*K
  let mh := (i+1)*dim
  let qh := min ((j+1)*dim) (R*K)
  let a := secantNum D mh qh
  let b := normalizerNum R D (i*dim) (j*dim)
  a^2*D*(D+mh+qh) < 2*b^2

instance (R dim K i j : Nat) : Decidable (RectBound R dim K i j) :=
  by
    unfold RectBound
    exact Nat.decLt _ _

/-- Adaptive quadtree certificate. The first disjunct discards the part above the diagonal,
the second discards the part beyond the order cap, and the third accepts the rectangle.
Otherwise all four children must pass. -/
def cover (R dim : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, K, i, j => decide (i < j) || decide (R*K < j*dim) || decide (RectBound R dim K i j)
  | f+1, K, i, j =>
    decide (i < j) || decide (R*K < j*dim) || decide (RectBound R dim K i j) ||
    (cover R dim f (2*K) (2*i) (2*j) &&
      cover R dim f (2*K) (2*i+1) (2*j) &&
      cover R dim f (2*K) (2*i) (2*j+1) &&
      cover R dim f (2*K) (2*i+1) (2*j+1))

/-- The separate dimension-twelve rectangle inequality with the cosine improvement. -/
def Dim12Bound (i : Nat) : Prop :=
  let D := 132*128
  let q := 11*128
  let mh := q+i+1
  let a := secantNum D mh q
  let b := normalizerNum 11 D (q+i) q
  let C := (D+2*mh)^2
  let W := D-11*mh
  let Z := D+mh+q
  a^2*D^2*C*Z < (2*D*C + 8*W*D*Z)*b^2

instance (i : Nat) : Decidable (Dim12Bound i) :=
  by
    unfold Dim12Bound
    exact Nat.decLt _ _


set_option maxRecDepth 12000

private theorem grid_dim_twelve : (List.range 128).all (fun i => decide (Dim12Bound i)) = true := by
  decide +kernel

/-- The adaptive arithmetic cover for stable rank eleven in orders at least thirteen. -/
theorem rank_eleven_cover : cover 11 13 8 1 0 0 = true := by
  decide +kernel

/-- The adaptive arithmetic cover for stable rank ten in orders at least twenty-eight. -/
theorem rank_ten_cover : cover 10 28 7 1 0 0 = true := by
  decide +kernel

/-- The exact one-dimensional comparison with the cosine improvement at order twelve. -/
theorem dim_twelve_rect {i : Nat} (hi : i < 128) : Dim12Bound i := by
  exact of_decide_eq_true (List.all_eq_true.mp grid_dim_twelve i (List.mem_range.mpr hi))

#print axioms rank_eleven_cover
#print axioms rank_ten_cover
#print axioms dim_twelve_rect

end HardyGamma
