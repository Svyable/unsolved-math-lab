import EccentricPolyaShard0
import EccentricPolyaShard1
import EccentricPolyaShard2
import EccentricPolyaShard3
import EccentricPolyaShard4
import EccentricPolyaShard5
import EccentricPolyaShard6
import EccentricPolyaShard7
import EccentricPolyaShard8
import EccentricPolyaShard9
import EccentricPolyaShard10
import EccentricPolyaShard11
import EccentricPolyaShard12
import EccentricPolyaShard13
import EccentricPolyaShard14
import EccentricPolyaShard15
import EccentricPolyaShard16
import EccentricPolyaShard17
import EccentricPolyaShard18
import EccentricPolyaShard19
import EccentricPolyaShard20
import EccentricPolyaShard42
import EccentricPolyaShard43
import EccentricPolyaShard44
import EccentricPolyaShard45
import EccentricPolyaShard46
import EccentricPolyaShard47
import EccentricPolyaShard48
import EccentricPolyaShard49
import EccentricPolyaShard50
import EccentricPolyaShard51
import EccentricPolyaShard52
import EccentricPolyaShard53
import EccentricPolyaApply
namespace EccentricPolya.Trial
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem cell0 : Certified ⟨11,56000,56200,0,22000⟩ :=
  certify (V := C0P0.vs) (W := C0P1.vs) (by decide +kernel)
    (by decide +kernel) C0P0.ok C0P1.ok
theorem cell1 : Certified ⟨11,56000,56200,22000,44000⟩ :=
  certify (V := C1P0.vs) (W := C1P1.vs) (by decide +kernel)
    (by decide +kernel) C1P0.ok C1P1.ok
theorem cell2 : Certified ⟨13,52400,53600,0,5950⟩ :=
  certify (V := C2P0.vs) (W := C2P1.vs) (by decide +kernel)
    (by decide +kernel) C2P0.ok C2P1.ok
theorem cell3 : Certified ⟨13,52400,53600,5950,11900⟩ :=
  certify (V := C3P0.vs) (W := C3P1.vs) (by decide +kernel)
    (by decide +kernel) C3P0.ok C3P1.ok
theorem cell4 : Certified ⟨13,52400,53600,11900,23800⟩ :=
  certify (V := C4P0.vs) (W := C4P1.vs) (by decide +kernel)
    (by decide +kernel) C4P0.ok C4P1.ok
theorem cell5 : Certified ⟨13,52400,53600,23800,35700⟩ :=
  certify (V := C5P0.vs) (W := C5P1.vs) (by decide +kernel)
    (by decide +kernel) C5P0.ok C5P1.ok
theorem cell6 : Certified ⟨13,52400,53600,35700,47600⟩ :=
  certify (V := C6P0.vs) (W := C6P1.vs) (by decide +kernel)
    (by decide +kernel) C6P0.ok C6P1.ok
theorem cell7 : Certified ⟨13,62200,63000,0,18900⟩ :=
  certify (V := C7P0.vs) (W := C7P1.vs) (by decide +kernel)
    (by decide +kernel) C7P0.ok C7P1.ok
theorem cell8 : Certified ⟨13,62200,63000,18900,28350⟩ :=
  certify (V := C8P0.vs) (W := C8P1.vs) (by decide +kernel)
    (by decide +kernel) C8P0.ok C8P1.ok
theorem cell9 : Certified ⟨13,62200,63000,28350,37800⟩ :=
  certify (V := C9P0.vs) (W := C9P1.vs) (by decide +kernel)
    (by decide +kernel) C9P0.ok C9P1.ok
theorem cell10 : Certified ⟨17,70600,71000,0,14700⟩ :=
  certify (V := C10P0.vs) (W := C10P1.vs) (by decide +kernel)
    (by decide +kernel) C10P0.ok C10P1.ok
theorem cell11 : Certified ⟨17,70600,71000,14700,22050⟩ :=
  certify (V := C11P0.vs) (W := C11P1.vs) (by decide +kernel)
    (by decide +kernel) C11P0.ok C11P1.ok
theorem cell12 : Certified ⟨17,70600,71000,22050,29400⟩ :=
  certify (V := C12P0.vs) (W := C12P1.vs) (by decide +kernel)
    (by decide +kernel) C12P0.ok C12P1.ok
theorem cell13 : Certified ⟨19,66100,66800,0,4237⟩ :=
  certify (V := C13P0.vs) (W := C13P1.vs) (by decide +kernel)
    (by decide +kernel) C13P0.ok C13P1.ok
theorem cell14 : Certified ⟨19,66100,66800,4237,8475⟩ :=
  certify (V := C14P0.vs) (W := C14P1.vs) (by decide +kernel)
    (by decide +kernel) C14P0.ok C14P1.ok
theorem cell15 : Certified ⟨19,66100,66800,8475,16950⟩ :=
  certify (V := C15P0.vs) (W := C15P1.vs) (by decide +kernel)
    (by decide +kernel) C15P0.ok C15P1.ok
theorem cell16 : Certified ⟨19,66100,66800,16950,25425⟩ :=
  certify (V := C16P0.vs) (W := C16P1.vs) (by decide +kernel)
    (by decide +kernel) C16P0.ok C16P1.ok
theorem cell17 : Certified ⟨19,66100,66800,25425,33900⟩ :=
  certify (V := C17P0.vs) (W := C17P1.vs) (by decide +kernel)
    (by decide +kernel) C17P0.ok C17P1.ok
theorem cell18 : Certified ⟨19,73100,73400,0,13450⟩ :=
  certify (V := C18P0.vs) (W := C18P1.vs) (by decide +kernel)
    (by decide +kernel) C18P0.ok C18P1.ok
theorem cell19 : Certified ⟨19,73100,73400,13450,20175⟩ :=
  certify (V := C19P0.vs) (W := C19P1.vs) (by decide +kernel)
    (by decide +kernel) C19P0.ok C19P1.ok
theorem cell20 : Certified ⟨19,73100,73400,20175,26900⟩ :=
  certify (V := C20P0.vs) (W := C20P1.vs) (by decide +kernel)
    (by decide +kernel) C20P0.ok C20P1.ok
theorem cell21 : Certified ⟨79,83272,83278,0,4182⟩ :=
  certify (V := C21P0.vs) (W := C21P1.vs) (by decide +kernel)
    (by decide +kernel) C21P0.ok C21P1.ok
theorem cell22 : Certified ⟨79,83272,83278,4182,8364⟩ :=
  certify (V := C22P0.vs) (W := C22P1.vs) (by decide +kernel)
    (by decide +kernel) C22P0.ok C22P1.ok
theorem cell23 : Certified ⟨79,83272,83278,8364,12546⟩ :=
  certify (V := C23P0.vs) (W := C23P1.vs) (by decide +kernel)
    (by decide +kernel) C23P0.ok C23P1.ok
theorem cell24 : Certified ⟨79,83272,83278,12546,14637⟩ :=
  certify (V := C24P0.vs) (W := C24P1.vs) (by decide +kernel)
    (by decide +kernel) C24P0.ok C24P1.ok
theorem cell25 : Certified ⟨79,83272,83278,14637,15682⟩ :=
  certify (V := C25P0.vs) (W := C25P1.vs) (by decide +kernel)
    (by decide +kernel) C25P0.ok C25P1.ok
theorem cell26 : Certified ⟨79,83272,83278,15682,16728⟩ :=
  certify (V := C26P0.vs) (W := C26P1.vs) (by decide +kernel)
    (by decide +kernel) C26P0.ok C26P1.ok
theorem band0 : Tile 11 56000 56200 0 (100000-56000) := (.join (m := 22000) (.leaf cell0) (.leaf cell1))
theorem band1 : Tile 13 52400 53600 0 (100000-52400) := (.join (m := 11900) (.join (m := 5950) (.leaf cell2) (.leaf cell3)) (.join (m := 23800) (.leaf cell4) (.join (m := 35700) (.leaf cell5) (.leaf cell6))))
theorem band2 : Tile 13 62200 63000 0 (100000-62200) := (.join (m := 18900) (.leaf cell7) (.join (m := 28350) (.leaf cell8) (.leaf cell9)))
theorem band3 : Tile 17 70600 71000 0 (100000-70600) := (.join (m := 14700) (.leaf cell10) (.join (m := 22050) (.leaf cell11) (.leaf cell12)))
theorem band4 : Tile 19 66100 66800 0 (100000-66100) := (.join (m := 8475) (.join (m := 4237) (.leaf cell13) (.leaf cell14)) (.join (m := 16950) (.leaf cell15) (.join (m := 25425) (.leaf cell16) (.leaf cell17))))
theorem band5 : Tile 19 73100 73400 0 (100000-73100) := (.join (m := 13450) (.leaf cell18) (.join (m := 20175) (.leaf cell19) (.leaf cell20)))
theorem band6 : Tile 79 83272 83278 0 (100000-83272) := (.join (m := 12546) (.join (m := 4182) (.leaf cell21) (.join (m := 8364) (.leaf cell22) (.leaf cell23))) (.join (m := 14637) (.leaf cell24) (.join (m := 15682) (.leaf cell25) (.leaf cell26))))
theorem allTiles : AllTiles := by
  intro k l h mem
  simp only [Miller.strips, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6

theorem through300 {F : Nat → Nat} {k : Nat} {r d μ : ℝ}
    (lo : 10 ≤ k) (hi : k < 301) (hr : 0 < r) (small : r < 1)
    (inside : |d| ≤ 1-r)
    (law : Miller.DiskLaw F)
    (angular : r^3*μ ≤ (Window.charge k:ℝ))
    (cut : ∀ t u : Nat, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ))
    (variational : Variational k r |d| μ) :
    (1-r^2)*μ < 4*(k:ℝ) :=
  fromTiles allTiles lo hi hr small (abs_nonneg d) inside law angular cut variational

end EccentricPolya.Trial
#print axioms EccentricPolya.Trial.allTiles
#print axioms EccentricPolya.Trial.through300
