import PolyaDegreeTwelveMoments

/-!
# Higher-degree real moments for switched physical trials
Only degrees thirteen and fourteen extend the existing exact table.
-/
noncomputable section
set_option maxHeartbeats 150000000
open Set MeasureTheory
namespace EccentricPolya.SobolevTransverse

def degreeFourteenMoment (d r : ℝ) : ℕ → ℕ → ℝ
  | 0,14 => (429/16384:ℝ)*r^16
  | 1,12 => (33/1024:ℝ)*d*r^14
  | 2,12 => (33/1024:ℝ)*d^2*r^14 + (33/16384:ℝ)*r^16
  | 3,10 => (21/512:ℝ)*d^3*r^12 + (9/1024:ℝ)*d*r^14
  | 4,10 => (21/512:ℝ)*d^4*r^12 + (9/512:ℝ)*d^2*r^14 + (9/16384:ℝ)*r^16
  | 5,8 => (7/128:ℝ)*d^5*r^10 + (35/768:ℝ)*d^3*r^12 + (5/1024:ℝ)*d*r^14
  | 6,8 => (7/128:ℝ)*d^6*r^10 + (35/512:ℝ)*d^4*r^12 + (15/1024:ℝ)*d^2*r^14 + (5/16384:ℝ)*r^16
  | 7,6 => (5/64:ℝ)*d^7*r^8 + (21/128:ℝ)*d^5*r^10 + (35/512:ℝ)*d^3*r^12 + (5/1024:ℝ)*d*r^14
  | 8,6 => (5/64:ℝ)*d^8*r^8 + (7/32:ℝ)*d^6*r^10 + (35/256:ℝ)*d^4*r^12 + (5/256:ℝ)*d^2*r^14 + (5/16384:ℝ)*r^16
  | 9,4 => (1/8:ℝ)*d^9*r^6 + (9/16:ℝ)*d^7*r^8 + (189/320:ℝ)*d^5*r^10 + (21/128:ℝ)*d^3*r^12 + (9/1024:ℝ)*d*r^14
  | 10,4 => (1/8:ℝ)*d^10*r^6 + (45/64:ℝ)*d^8*r^8 + (63/64:ℝ)*d^6*r^10 + (105/256:ℝ)*d^4*r^12 + (45/1024:ℝ)*d^2*r^14 + (9/16384:ℝ)*r^16
  | 11,2 => (1/4:ℝ)*d^11*r^4 + (55/24:ℝ)*d^9*r^6 + (165/32:ℝ)*d^7*r^8 + (231/64:ℝ)*d^5*r^10 + (385/512:ℝ)*d^3*r^12 + (33/1024:ℝ)*d*r^14
  | 12,2 => (1/4:ℝ)*d^12*r^4 + (11/4:ℝ)*d^10*r^6 + (495/64:ℝ)*d^8*r^8 + (231/32:ℝ)*d^6*r^10 + (1155/512:ℝ)*d^4*r^12 + (99/512:ℝ)*d^2*r^14 + (33/16384:ℝ)*r^16
  | 13,0 => d^13*r^2 + (39/2:ℝ)*d^11*r^4 + (715/8:ℝ)*d^9*r^6 + (2145/16:ℝ)*d^7*r^8 + (9009/128:ℝ)*d^5*r^10 + (3003/256:ℝ)*d^3*r^12 + (429/1024:ℝ)*d*r^14
  | 14,0 => d^14*r^2 + (91/4:ℝ)*d^12*r^4 + (1001/8:ℝ)*d^10*r^6 + (15015/64:ℝ)*d^8*r^8 + (21021/128:ℝ)*d^6*r^10 + (21021/512:ℝ)*d^4*r^12 + (3003/1024:ℝ)*d^2*r^14 + (429/16384:ℝ)*r^16
  | i,j => degreeTwelveMoment d r i j

theorem degreeFourteenExact (d r : ℝ) (i j : ℕ) (h : i+j≤14) :
    normalizedRealMoment d r i j = degreeFourteenMoment d r i j := by
  have hi : i≤14 := by omega
  have hj : j≤14 := by omega
  interval_cases i <;> interval_cases j
  all_goals try omega
  all_goals try exact degreeTwelveExact d r _ _ (by decide)
  all_goals norm_num [normalizedRealMoment,realPhase,degreeFourteenMoment,degreeTwelveMoment,degreeTenMoment]
  all_goals
    norm_num [realBinomialCoeff,realComplexMoment,Finset.sum_range_succ,Nat.choose]
  all_goals ring

def degreeFourteenTerms (d r : ℝ) (T : List TrialTerm) : ℝ :=
  (T.map fun t => (t.coeff:ℝ)*
      (degreeFourteenMoment 0 1 t.xdeg t.ydeg-degreeFourteenMoment d r t.xdeg t.ydeg)).sum

theorem termsDegreeFourteenExact (d r : ℝ) (T : List TrialTerm)
    (h : validTerms 14 T) :
    termsNormalized d r T = degreeFourteenTerms d r T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
      have ht := h t (by simp)
      have hT : validTerms 14 T := fun u hu => h u (by simp [hu])
      change termNormalized d r t+termsNormalized d r T =
        (t.coeff:ℝ)*(degreeFourteenMoment 0 1 t.xdeg t.ydeg-degreeFourteenMoment d r t.xdeg t.ydeg)+degreeFourteenTerms d r T
      rw [ih hT,termNormalized,degreeFourteenExact 0 1 _ _ ht,degreeFourteenExact d r _ _ ht]

private theorem productValidFourteen (A B : List TrialTerm)
    (ha : validTerms 7 A) (hb : validTerms 7 B) :
    validTerms 14 (termsMul A B) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨a,ha',hm⟩
  rcases List.mem_map.mp hm with ⟨b,hb',rfl⟩
  have h1 := ha a ha'
  have h2 := hb b hb'
  change (a.xdeg+b.xdeg)+(a.ydeg+b.ydeg)≤14
  omega

private theorem partialValidSeven (A : List TrialTerm) (l : Fin 2)
    (ha : validTerms 7 A) : validTerms 7 (termsPartial l A) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨a,ha',rfl⟩
  have h1 := ha a ha'
  by_cases hl : l=0
  · simp [termPartial,hl]; omega
  · simp [termPartial,hl]; omega

def degreeFourteenBudget (d r k : ℝ) (A B : List TrialTerm) : ℝ :=
  30*(4*k*degreeFourteenTerms d r (termsMul A B) -
    (1-r^2)*(∑ l : Fin 2, degreeFourteenTerms d r (termsMul (termsPartial l A) (termsPartial l B))))

theorem sparseBudgetDegreeFourteen (d r k : ℝ) (A B : List TrialTerm)
    (ha : validTerms 7 A) (hb : validTerms 7 B) :
    sparseBudget d r k A B=degreeFourteenBudget d r k A B := by
  unfold sparseBudget degreeFourteenBudget
  rw [termsDegreeFourteenExact d r _ (productValidFourteen A B ha hb)]
  congr 3
  apply Finset.sum_congr rfl
  intro l _
  exact termsDegreeFourteenExact d r _ (productValidFourteen _ _ (partialValidSeven A l ha) (partialValidSeven B l hb))

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.degreeFourteenExact
#print axioms EccentricPolya.SobolevTransverse.termsDegreeFourteenExact
#print axioms EccentricPolya.SobolevTransverse.sparseBudgetDegreeFourteen
