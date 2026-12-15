import FiveSmall
namespace Seven.Gap
set_option maxHeartbeats 5000000

def slope (j : Int) := 7*j^6-70*j^4+147*j^2-36

theorem tangent {x q j : Int} (hj : -3 ≤ j ∧ j ≤ 3) (hd : q ∣ x-j) :
    q^2 ∣ F x - slope j * (x-j) := by
  have h : F j = 0 := by
    have e : j= -3 ∨ j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hd2 := Int.mul_dvd_mul hd hd
  rw [show q^2=q*q by grind]
  apply Int.dvd_trans hd2
  refine ⟨x^5+2*j*x^4+3*j^2*x^3+4*j^3*x^2+5*j^4*x+6*j^5
    -14*(x^3+2*j*x^2+3*j^2*x+4*j^3)+49*(x+2*j), ?_⟩
  unfold F at h ⊢
  unfold slope
  grind

theorem link {x y q i j : Int} (hx : 1200 ≤ x) (hy : x < y) (hu : y ≤ 2*x)
    (hf : F y = 5*F x) (hi : i=2 ∨ i= -2) (hj : -3 ≤ j ∧ j ≤ 3)
    (ha : q ∣ x-i) (hb : q ∣ y-j) : q^2 ≤ 3000*x := by
  have ht := tangent (by omega : -3 ≤ i ∧ i ≤ 3) ha
  have ht' := tangent hj hb
  have es : slope i = -120 := by rcases hi with rfl|rfl <;> decide
  have ej : slope j= -120 ∨ slope j= -36 ∨ slope j=48 ∨ slope j=720 := by
    have e : j= -3 ∨ j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [es] at ht
  rw [hf] at ht'
  have hh := Int.dvd_sub (show q^2 ∣ 5*(F x - (-120)*(x-i)) from Int.dvd_mul_of_dvd_right ht) ht'
  rcases ej with e|e|e|e <;> rw [e] at hh <;>
    exact Int.le_trans (Int.le_of_dvd (by omega) hh) (by omega)

#print axioms tangent
#print axioms link
end Seven.Gap
