import PolyaStripNative
import EccentricPolyaClosedNative

/-!
# Seven exact physical strip bands

The generated integer certificates are unchanged #217 source, rechecked
and replayed on the same native Mathlib pin as the actual Sobolev proof.
All 27 cells are used. The remaining disk/angle schedule is separate,
and this result covers only nonnegative displacement.
-/
noncomputable section
namespace EccentricPolya.StripBands
open Trial StripNative SobolevTransverse

def bands : List (ℕ × ℕ × ℕ) :=
  [(11,56000,56200),(13,52400,53600),(13,62200,63000),
    (17,70600,71000),(19,66100,66800),(19,73100,73400),(79,83272,83278)]

/-- All seven actual strip bounds, consuming the original 27
kernel-rechecked arithmetic cells. -/
theorem actual_seven_bands (k l h : ℕ) (hm : (k,l,h)∈bands)
    (d r : ℝ) (hr : 0<r) (hd : 0≤d) (hf : |d|+r<1)
    (lo : (l:ℝ)^2≤r^2*10000000000) (hi : r^2*10000000000≤(h:ℝ)^2) :
    (1-r^2)*(admissibleDomain d r hr hf).mu k < 4*(k:ℝ) := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact native_strip 11 56000 56200 d r hr hd hf band0 lo hi
  · exact native_strip 13 52400 53600 d r hr hd hf band1 lo hi
  · exact native_strip 13 62200 63000 d r hr hd hf band2 lo hi
  · exact native_strip 17 70600 71000 d r hr hd hf band3 lo hi
  · exact native_strip 19 66100 66800 d r hr hd hf band4 lo hi
  · exact native_strip 19 73100 73400 d r hr hd hf band5 lo hi
  · exact native_strip 79 83272 83278 d r hr hd hf band6 lo hi

/-- A strictly eccentric, nonconcentric, high-index physical client. -/
theorem example_eccentric_11 :
    (1-(561/1000:ℝ)^2)*(admissibleDomain (1/10) (561/1000)
      (by norm_num) (by norm_num)).mu 11 < 44 := by
  have h := actual_seven_bands 11 56000 56200 (by decide) (1/10) (561/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end EccentricPolya.StripBands
#print axioms EccentricPolya.StripBands.actual_seven_bands
#print axioms EccentricPolya.StripBands.example_eccentric_11
