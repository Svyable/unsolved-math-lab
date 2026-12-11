
namespace SidonOwnershipPath

/-- Sum uniqueness on the ambient set, including repeated marks. -/
def Sidon (A : Int → Prop) : Prop :=
  ∀ a b c d : Int, A a → A b → A c → A d →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Edge (A L R B : Int → Prop) (N a b x y : Int) : Prop where
  left_mem : L a
  right_mem : R b
  source_mem : B x
  target_mem : B y
  left_A : A a
  right_A : A b
  source_A : A x
  target_A : A y
  forward : x < y
  equation : x + a + N = y + b

theorem endpoints_unique {A : Int → Prop} (hS : Sidon A)
    {x y u v : Int} (hx : A x) (hy : A y) (hu : A u) (hv : A v)
    (hxy : x < y) (_huv : u < v) (hd : y - x = v - u) :
    x = u ∧ y = v := by
  rcases hS y u v x hy hu hv hx (by omega) with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

theorem same_source_left {A L R B : Int → Prop} {N a b c x y z : Int}
    (hS : Sidon A) (hBR : ∀ t, B t → R t → False)
    (e : Edge A L R B N a b x y) (f : Edge A L R B N a c x z) :
    y = z ∧ b = c := by
  have h := hS y b z c e.target_A e.right_A f.target_A f.right_A
    (by have := e.equation; have := f.equation; omega)
  rcases h with h | h
  · exact h
  · exact False.elim (hBR y e.target_mem (h.1.symm ▸ f.right_mem))

theorem same_source_right {A L R B : Int → Prop} {N a b c x y z : Int}
    (hS : Sidon A) (hBL : ∀ t, B t → L t → False)
    (e : Edge A L R B N a b x y) (f : Edge A L R B N c b x z) :
    y = z ∧ a = c := by
  have h := hS y c z a e.target_A f.left_A f.target_A e.left_A
    (by have := e.equation; have := f.equation; omega)
  rcases h with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact False.elim (hBL y e.target_mem (h.1.symm ▸ e.left_mem))

/-- A two-edge path is determined by the unordered left and right label
multisets separately. This is stronger than fixing individual edge labels. -/
theorem two_step_fingerprint {A L R B : Int → Prop} {N : Int}
    (hS : Sidon A) (hBL : ∀ t, B t → L t → False)
    (hBR : ∀ t, B t → R t → False)
    {a b c d a' b' c' d' x y z u v w : Int}
    (e : Edge A L R B N a b x y)
    (f : Edge A L R B N c d y z)
    (g : Edge A L R B N a' b' u v)
    (k : Edge A L R B N c' d' v w)
    (hL : (a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a))
    (hR : (b' = b ∧ d' = d) ∨ (b' = d ∧ d' = b)) :
    x = u ∧ y = v ∧ z = w ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hl : a + c = a' + c' := by rcases hL with h | h <;> omega
  have hr : b + d = b' + d' := by rcases hR with h | h <;> omega
  have hdist : z - x = w - u := by
    have := e.equation
    have := f.equation
    have := g.equation
    have := k.equation
    omega
  obtain ⟨rfl, rfl⟩ := endpoints_unique hS e.source_A f.target_A
    g.source_A k.target_A (Int.lt_trans e.forward f.forward)
    (Int.lt_trans g.forward k.forward) hdist
  rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := same_source_left hS hBR e g
    exact ⟨rfl, h.1, rfl, rfl, rfl, rfl, rfl⟩
  · have h := same_source_left hS hBR e g
    exact ⟨rfl, h.1, rfl, rfl, h.2, rfl, h.2.symm⟩
  · have h := same_source_right hS hBL e g
    exact ⟨rfl, h.1, rfl, h.2, rfl, h.2.symm, rfl⟩
  · have hdy : z - y = v - x := by
      have := f.equation
      have := g.equation
      omega
    have h := endpoints_unique hS f.source_A f.target_A g.source_A g.target_A
      f.forward g.forward hdy
    have := e.forward
    omega

#print axioms endpoints_unique
#print axioms same_source_left
#print axioms same_source_right
#print axioms two_step_fingerprint

end SidonOwnershipPath
