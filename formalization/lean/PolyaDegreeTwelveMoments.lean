import PolyaSparseBudget

/-!
# Higher-degree real moments for switched physical trials
Only degrees eleven and twelve extend the existing exact table.
-/
noncomputable section
set_option maxHeartbeats 150000000
open Set MeasureTheory
namespace EccentricPolya.SobolevTransverse

def degreeTwelveMoment (d r : ℝ) : ℕ → ℕ → ℝ
  | 0,12 => (33/1024:ℝ)*r^14
  | 1,10 => (21/512:ℝ)*d*r^12
  | 2,10 => (21/512:ℝ)*d^2*r^12 + (3/1024:ℝ)*r^14
  | 3,8 => (7/128:ℝ)*d^3*r^10 + (7/512:ℝ)*d*r^12
  | 4,8 => (7/128:ℝ)*d^4*r^10 + (7/256:ℝ)*d^2*r^12 + (1/1024:ℝ)*r^14
  | 5,6 => (5/64:ℝ)*d^5*r^8 + (5/64:ℝ)*d^3*r^10 + (5/512:ℝ)*d*r^12
  | 6,6 => (5/64:ℝ)*d^6*r^8 + (15/128:ℝ)*d^4*r^10 + (15/512:ℝ)*d^2*r^12 + (5/7168:ℝ)*r^14
  | 7,4 => (1/8:ℝ)*d^7*r^6 + (21/64:ℝ)*d^5*r^8 + (21/128:ℝ)*d^3*r^10 + (7/512:ℝ)*d*r^12
  | 8,4 => (1/8:ℝ)*d^8*r^6 + (7/16:ℝ)*d^6*r^8 + (21/64:ℝ)*d^4*r^10 + (7/128:ℝ)*d^2*r^12 + (1/1024:ℝ)*r^14
  | 9,2 => (1/4:ℝ)*d^9*r^4 + (3/2:ℝ)*d^7*r^6 + (63/32:ℝ)*d^5*r^8 + (21/32:ℝ)*d^3*r^10 + (21/512:ℝ)*d*r^12
  | 10,2 => (1/4:ℝ)*d^10*r^4 + (15/8:ℝ)*d^8*r^6 + (105/32:ℝ)*d^6*r^8 + (105/64:ℝ)*d^4*r^10 + (105/512:ℝ)*d^2*r^12 + (3/1024:ℝ)*r^14
  | 11,0 => d^11*r^2 + (55/4:ℝ)*d^9*r^4 + (165/4:ℝ)*d^7*r^6 + (1155/32:ℝ)*d^5*r^8 + (1155/128:ℝ)*d^3*r^10 + (231/512:ℝ)*d*r^12
  | 12,0 => d^12*r^2 + (33/2:ℝ)*d^10*r^4 + (495/8:ℝ)*d^8*r^6 + (1155/16:ℝ)*d^6*r^8 + (3465/128:ℝ)*d^4*r^10 + (693/256:ℝ)*d^2*r^12 + (33/1024:ℝ)*r^14
  | i,j => degreeTenMoment d r i j

theorem degreeTwelveExact (d r : ℝ) (i j : ℕ) (h : i+j≤12) :
    normalizedRealMoment d r i j = degreeTwelveMoment d r i j := by
  have hi : i≤12 := by omega
  have hj : j≤12 := by omega
  interval_cases i <;> interval_cases j
  all_goals try omega
  all_goals try exact degreeTenExact d r _ _ (by decide)
  all_goals norm_num [normalizedRealMoment,realPhase,degreeTwelveMoment,degreeTenMoment]
  all_goals
    norm_num [realBinomialCoeff,realComplexMoment,Finset.sum_range_succ,Nat.choose]
  all_goals ring

def degreeTwelveTerms (d r : ℝ) (T : List TrialTerm) : ℝ :=
  (T.map fun t => (t.coeff:ℝ)*
      (degreeTwelveMoment 0 1 t.xdeg t.ydeg-degreeTwelveMoment d r t.xdeg t.ydeg)).sum

theorem termsDegreeTwelveExact (d r : ℝ) (T : List TrialTerm)
    (h : validTerms 12 T) :
    termsNormalized d r T = degreeTwelveTerms d r T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
      have ht := h t (by simp)
      have hT : validTerms 12 T := fun u hu => h u (by simp [hu])
      change termNormalized d r t+termsNormalized d r T =
        (t.coeff:ℝ)*(degreeTwelveMoment 0 1 t.xdeg t.ydeg-degreeTwelveMoment d r t.xdeg t.ydeg)+degreeTwelveTerms d r T
      rw [ih hT,termNormalized,degreeTwelveExact 0 1 _ _ ht,degreeTwelveExact d r _ _ ht]

private theorem productValidTwelve (A B : List TrialTerm)
    (ha : validTerms 6 A) (hb : validTerms 6 B) :
    validTerms 12 (termsMul A B) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨a,ha',hm⟩
  rcases List.mem_map.mp hm with ⟨b,hb',rfl⟩
  have h1 := ha a ha'
  have h2 := hb b hb'
  change (a.xdeg+b.xdeg)+(a.ydeg+b.ydeg)≤12
  omega

private theorem partialValidSix (A : List TrialTerm) (l : Fin 2)
    (ha : validTerms 6 A) : validTerms 6 (termsPartial l A) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨a,ha',rfl⟩
  have h1 := ha a ha'
  by_cases hl : l=0
  · simp [termPartial,hl]; omega
  · simp [termPartial,hl]; omega

def degreeTwelveBudget (d r k : ℝ) (A B : List TrialTerm) : ℝ :=
  30*(4*k*degreeTwelveTerms d r (termsMul A B) -
    (1-r^2)*(∑ l : Fin 2, degreeTwelveTerms d r (termsMul (termsPartial l A) (termsPartial l B))))

theorem sparseBudgetDegreeTwelve (d r k : ℝ) (A B : List TrialTerm)
    (ha : validTerms 6 A) (hb : validTerms 6 B) :
    sparseBudget d r k A B=degreeTwelveBudget d r k A B := by
  unfold sparseBudget degreeTwelveBudget
  rw [termsDegreeTwelveExact d r _ (productValidTwelve A B ha hb)]
  congr 3
  apply Finset.sum_congr rfl
  intro l _
  exact termsDegreeTwelveExact d r _ (productValidTwelve _ _ (partialValidSix A l ha) (partialValidSix B l hb))

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.degreeTwelveExact
#print axioms EccentricPolya.SobolevTransverse.termsDegreeTwelveExact
#print axioms EccentricPolya.SobolevTransverse.sparseBudgetDegreeTwelve
