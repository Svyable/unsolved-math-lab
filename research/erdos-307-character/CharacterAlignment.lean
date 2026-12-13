import CharacterArithmetic00
import CharacterArithmetic01
import CharacterArithmetic02
import CharacterArithmetic03
import CharacterArithmetic04
import CharacterArithmetic05
import CharacterArithmetic06
import CharacterArithmetic07
import CharacterArithmetic08
import CharacterArithmetic09
import CharacterArithmetic10

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity

def taggedRows : List (Nat × Row) := certificatePrimes.zip certificateRows

theorem tagged_first_checked : taggedRows.map Prod.fst = certificatePrimes := by decide

theorem tagged_second_checked : taggedRows.map Prod.snd = certificateRows := by decide

theorem arithmetic_rows_checked : CheckedRows taggedRows :=
  .cons row000_arithmetic (
    .cons row001_arithmetic (
    .cons row002_arithmetic (
    .cons row003_arithmetic (
    .cons row004_arithmetic (
    .cons row005_arithmetic (
    .cons row006_arithmetic (
    .cons row007_arithmetic (
    .cons row008_arithmetic (
    .cons row009_arithmetic (
    .cons row010_arithmetic (
    .cons row011_arithmetic (
    .cons row012_arithmetic (
    .cons row013_arithmetic (
    .cons row014_arithmetic (
    .cons row015_arithmetic (
    .cons row016_arithmetic (
    .cons row017_arithmetic (
    .cons row018_arithmetic (
    .cons row019_arithmetic (
    .cons row020_arithmetic (
    .cons row021_arithmetic (
    .cons row022_arithmetic (
    .cons row023_arithmetic (
    .cons row024_arithmetic (
    .cons row025_arithmetic (
    .cons row026_arithmetic (
    .cons row027_arithmetic (
    .cons row028_arithmetic (
    .cons row029_arithmetic (
    .cons row030_arithmetic (
    .cons row031_arithmetic (
    .cons row032_arithmetic (
    .cons row033_arithmetic (
    .cons row034_arithmetic (
    .cons row035_arithmetic (
    .cons row036_arithmetic (
    .cons row037_arithmetic (
    .cons row038_arithmetic (
    .cons row039_arithmetic (
    .cons row040_arithmetic (
    .cons row041_arithmetic (
    .cons row042_arithmetic (
    .cons row043_arithmetic (
    .cons row044_arithmetic (
    .cons row045_arithmetic (
    .cons row046_arithmetic (
    .cons row047_arithmetic (
    .cons row048_arithmetic (
    .cons row049_arithmetic (
    .cons row050_arithmetic (
    .cons row051_arithmetic (
    .cons row052_arithmetic (
    .cons row053_arithmetic (
    .cons row054_arithmetic (
    .cons row055_arithmetic (
    .cons row056_arithmetic (
    .cons row057_arithmetic (
    .cons row058_arithmetic (
    .cons row059_arithmetic (
    .cons row060_arithmetic (
    .cons row061_arithmetic (
    .cons row062_arithmetic (
    .cons row063_arithmetic (
    .cons row064_arithmetic (
    .cons row065_arithmetic (
    .cons row066_arithmetic (
    .cons row067_arithmetic (
    .cons row068_arithmetic (
    .cons row069_arithmetic (
    .cons row070_arithmetic (
    .cons row071_arithmetic (
    .cons row072_arithmetic (
    .cons row073_arithmetic (
    .cons row074_arithmetic (
    .cons row075_arithmetic (
    .cons row076_arithmetic (
    .cons row077_arithmetic (
    .cons row078_arithmetic (
    .cons row079_arithmetic (
    .cons row080_arithmetic (
    .cons row081_arithmetic (
    .cons row082_arithmetic (
    .cons row083_arithmetic (
    .cons row084_arithmetic (
    .cons row085_arithmetic (
    .cons row086_arithmetic (
    .cons row087_arithmetic (
    .cons row088_arithmetic (
    .cons row089_arithmetic (
    .cons row090_arithmetic (
    .cons row091_arithmetic (
    .cons row092_arithmetic (
    .cons row093_arithmetic (
    .cons row094_arithmetic (
    .cons row095_arithmetic (
    .cons row096_arithmetic (
    .cons row097_arithmetic (
    .cons row098_arithmetic (
    .cons row099_arithmetic (
    .cons row100_arithmetic (
    .cons row101_arithmetic (
    .cons row102_arithmetic (
    .cons row103_arithmetic (
    .cons row104_arithmetic (
    .cons row105_arithmetic (
    .cons row106_arithmetic (
    .cons row107_arithmetic (
    .cons row108_arithmetic (
    .cons row109_arithmetic (
    .cons row110_arithmetic (
    .cons row111_arithmetic (
    .cons row112_arithmetic (
    .cons row113_arithmetic (
    .cons row114_arithmetic (
    .cons row115_arithmetic (
    .cons row116_arithmetic (
    .cons row117_arithmetic (
    .cons row118_arithmetic (
    .cons row119_arithmetic (
    .cons row120_arithmetic (
    .cons row121_arithmetic (
    .cons row122_arithmetic (
    .cons row123_arithmetic (
    .cons row124_arithmetic (
    .cons row125_arithmetic (
    .cons row126_arithmetic (
    .cons row127_arithmetic (
    .cons row128_arithmetic (
    .cons row129_arithmetic (
    .cons row130_arithmetic (
    .cons row131_arithmetic (
    .cons row132_arithmetic (
    .cons row133_arithmetic (
    .cons row134_arithmetic (
    .cons row135_arithmetic (
    .cons row136_arithmetic (
    .cons row137_arithmetic (
    .cons row138_arithmetic (
    .cons row139_arithmetic (
    .cons row140_arithmetic (
    .cons row141_arithmetic (
    .cons row142_arithmetic (
    .cons row143_arithmetic (
    .cons row144_arithmetic (
    .cons row145_arithmetic (
    .cons row146_arithmetic (
    .cons row147_arithmetic (
    .cons row148_arithmetic (
    .cons row149_arithmetic (
    .cons row150_arithmetic (
    .cons row151_arithmetic (
    .cons row152_arithmetic (
    .cons row153_arithmetic (
    .cons row154_arithmetic (
    .cons row155_arithmetic (
    .cons row156_arithmetic (
    .cons row157_arithmetic (
    .cons row158_arithmetic (
    .cons row159_arithmetic (
    .cons row160_arithmetic (
    .cons row161_arithmetic (
    .cons row162_arithmetic (
    .cons row163_arithmetic (
    .cons row164_arithmetic (
    .cons row165_arithmetic (
    .cons row166_arithmetic (
    .cons row167_arithmetic (
    .cons row168_arithmetic (
    .cons row169_arithmetic (
    .cons row170_arithmetic (
    .cons row171_arithmetic (
    .cons row172_arithmetic (
    .cons row173_arithmetic (
    .cons row174_arithmetic (
    .cons row175_arithmetic (
    .cons row176_arithmetic (
    .cons row177_arithmetic (
    .cons row178_arithmetic (
    .cons row179_arithmetic (
    .cons row180_arithmetic (
    .cons row181_arithmetic (
    .cons row182_arithmetic (
    .cons row183_arithmetic (
    .cons row184_arithmetic (
    .cons row185_arithmetic (
    .cons row186_arithmetic (
    .cons row187_arithmetic (
    .cons row188_arithmetic (
    .cons row189_arithmetic (
    .cons row190_arithmetic (
    .cons row191_arithmetic (
    .cons row192_arithmetic (
    .cons row193_arithmetic (
    .cons row194_arithmetic (
    .cons row195_arithmetic (
    .cons row196_arithmetic (
    .cons row197_arithmetic (
    .cons row198_arithmetic (
    .cons row199_arithmetic (
    .cons row200_arithmetic (
    .cons row201_arithmetic (
    .cons row202_arithmetic (
    .cons row203_arithmetic (
    .cons row204_arithmetic (
    .cons row205_arithmetic (
    .cons row206_arithmetic (
    .cons row207_arithmetic (
    .cons row208_arithmetic (
    .cons row209_arithmetic (
    .cons row210_arithmetic (
    .cons row211_arithmetic (
    .cons row212_arithmetic (
    .cons row213_arithmetic (
    .cons row214_arithmetic (
    .cons row215_arithmetic (
    .cons row216_arithmetic (
    .cons row217_arithmetic (
    .cons row218_arithmetic (
    .cons row219_arithmetic (
    .cons row220_arithmetic (
    .cons row221_arithmetic (
    .cons row222_arithmetic (
    .cons row223_arithmetic (
    .cons row224_arithmetic (
    .cons row225_arithmetic (
    .cons row226_arithmetic (
    .cons row227_arithmetic (
    .cons row228_arithmetic (
    .cons row229_arithmetic (
    .cons row230_arithmetic (
    .cons row231_arithmetic (
    .cons row232_arithmetic (
    .cons row233_arithmetic (
    .cons row234_arithmetic (
    .cons row235_arithmetic (
    .cons row236_arithmetic (
    .cons row237_arithmetic (
    .cons row238_arithmetic (
    .cons row239_arithmetic (
    .cons row240_arithmetic (
    .cons row241_arithmetic (
    .cons row242_arithmetic (
    .cons row243_arithmetic (
    .cons row244_arithmetic (
    .cons row245_arithmetic (
    .cons row246_arithmetic (
    .cons row247_arithmetic (
    .cons row248_arithmetic (
    .cons row249_arithmetic (
    .cons row250_arithmetic (
    .cons row251_arithmetic (
    .cons row252_arithmetic (
    .cons row253_arithmetic (
    .cons row254_arithmetic (
    .cons row255_arithmetic (
    .cons row256_arithmetic (
    .cons row257_arithmetic (
    .cons row258_arithmetic (
    .cons row259_arithmetic (
    .cons row260_arithmetic (
    .cons row261_arithmetic (
    .cons row262_arithmetic (
    .cons row263_arithmetic (
    .cons row264_arithmetic (
    .cons row265_arithmetic (
    .cons row266_arithmetic (
    .cons row267_arithmetic (
    .cons row268_arithmetic (
    .cons row269_arithmetic (
    .cons row270_arithmetic (
    .cons row271_arithmetic (
    .cons row272_arithmetic (
    .cons row273_arithmetic (
    .cons row274_arithmetic (
    .cons row275_arithmetic (
    .cons row276_arithmetic (
    .cons row277_arithmetic (
    .cons row278_arithmetic (
    .cons row279_arithmetic (
    .cons row280_arithmetic (
    .cons row281_arithmetic (
    .cons row282_arithmetic (
    .cons row283_arithmetic (
    .cons row284_arithmetic (
    .cons row285_arithmetic (
    .cons row286_arithmetic (
    .cons row287_arithmetic (
    .cons row288_arithmetic (
    .cons row289_arithmetic (
    .cons row290_arithmetic (
    .cons row291_arithmetic (
    .cons row292_arithmetic (
    .cons row293_arithmetic (
    .cons row294_arithmetic (
    .cons row295_arithmetic (
    .cons row296_arithmetic (
    .cons row297_arithmetic (
    .cons row298_arithmetic (
    .cons row299_arithmetic (
    .cons row300_arithmetic (
    .cons row301_arithmetic (
    .cons row302_arithmetic (
    .cons row303_arithmetic (
    .cons row304_arithmetic (
    .cons row305_arithmetic (
    .cons row306_arithmetic (
    .cons row307_arithmetic (
    .cons row308_arithmetic (
    .cons row309_arithmetic (
    .cons row310_arithmetic (
    .cons row311_arithmetic (
    .cons row312_arithmetic (
    .cons row313_arithmetic (
    .cons row314_arithmetic (
    .cons row315_arithmetic (
    .cons row316_arithmetic (
    .cons row317_arithmetic (
    .cons row318_arithmetic (
    .cons row319_arithmetic (
    .cons row320_arithmetic (
    .cons row321_arithmetic (CheckedRows.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- No subset of the 643 optional coordinates obeys all 322 cofactor congruences.
This is an unconditional finite arithmetic obstruction. A proof that an original
Erdős-307 solution must lie in this support window is a separate obligation. -/
theorem no_optional_cofactor_system :
    ¬ ∃ x : Nat → Bool, ∀ p ∈ certificatePrimes,
      ((forcedProduct / p) * optionalProduct x) % p = (p - 4) % p := by
  intro ⟨x, hx⟩
  apply certificate_unsat
  refine ⟨x, ?_⟩
  intro r hr
  have hm : r ∈ taggedRows.map Prod.snd := by
    rw [tagged_second_checked]
    exact hr
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
  rcases t with ⟨p, s⟩
  change s = r at heq
  subst s
  have hp : p ∈ certificatePrimes := by
    rw [← tagged_first_checked]
    exact List.mem_map.mpr ⟨(p, r), ht, rfl⟩
  exact arithmetic_checked_implies_holds p r x
    (checkedRows_member arithmetic_rows_checked (p, r) ht) (hx p hp)

#print axioms tagged_first_checked
#print axioms tagged_second_checked
#print axioms arithmetic_rows_checked
#print axioms no_optional_cofactor_system
end Erdos307.SupportParity
