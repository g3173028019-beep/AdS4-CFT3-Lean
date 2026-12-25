import AdS4CFT3.MellinOddKKWardNineteenPhysicalShells
import AdS4CFT3.MellinOddKKNineteenSpectralTable
/-!
# Actual ninth odd mixed cut and full finite spinning tree wedge

Previous imports encapsulate the original four-leg subtractions at
both new external charges. The separately named older triangles are
the last source boundary; no new scalar, local residual or loop
agreement is assumed here.
-/
namespace AdS4CFT3.MellinOddKKNineteenWardObservables
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKWardNineteenTables (below3 below5)
open MellinOddKKNineteenSpectralTable (coefficient scalar mass share response)
open MellinOddKKFiniteTwistCutFrame (loop tree charge)
structure Earlier : Prop where
  atThree : ∀ i j,i+j≤7 → spectrum 3 i j=below3 i j
  atFive : ∀ i j,i+j≤6 → spectrum 5 i j=below5 i j
  others : ∀ b,2≤b → b≤8 → ∀ i j,i+j≤8-b → spectrum (oddCharge b) i j=table (oddCharge b) i j

theorem resolved (old:Earlier) {m l b:ℕ} (depth:m+l≤8) (channel:b≤m) :
    spectrum (oddCharge b) (m-b) l=coefficient b (m-b) l := by
  by_cases z:b=0
  · subst b
    rw [coefficient,if_pos rfl]
    norm_num only [oddCharge,Nat.cast_zero,mul_zero,zero_add,Nat.sub_zero]
    exact (MellinOddKKWardNineteenPhysicalShells.shell3 old.atThree _ _ depth).trans
      (MellinOddKKNineteenLiteralBridge.finite3 ⟨m,by omega⟩ ⟨l,by omega⟩ depth)
  by_cases o:b=1
  · subst b
    rw [coefficient,if_neg (by decide),if_pos rfl]
    norm_num only [oddCharge,Nat.cast_one,mul_one,Nat.reduceAdd,show (2:ℚ)+3=5 by norm_num]
    exact (MellinOddKKWardNineteenPhysicalShells.shell5 old.atFive _ _ (by omega)).trans
      (MellinOddKKNineteenLiteralBridge.finite5 ⟨m-1,by omega⟩ ⟨l,by omega⟩ (show m-1+l≤7 by omega))
  rw [coefficient,if_neg z,if_neg o]
  exact old.others _ (by omega) (by omega) _ _ (by omega)

def trueScalar (b q:ℕ):ℚ:=spectrum (oddCharge b) q 0
def measured (F:ℚ→ℚ):ℚ:=∑b∈range 9,tree trueScalar 8 b*F (charge 8 b)
theorem channelwise (old:Earlier) (b:ℕ) (hb:b≤8):tree trueScalar 8 b=mass b:=by
  unfold mass tree trueScalar scalar
  rw [resolved old (by decide : 8+0≤8) hb]
theorem all_detectors (old:Earlier) (F:ℚ→ℚ):measured F=response F:=by
  unfold measured response
  apply sum_congr rfl
  intro b hb
  rw [channelwise old b (by have:=mem_range.mp hb;omega)]
theorem original_loop (old:Earlier):measured (fun _=>1)=loop 8:=by
  rw [all_detectors old]
  unfold response
  simpa only [mul_one] using MellinOddKKNineteenSpectralTable.independently_summed
/-- Count independent charge-resolved spins separately from cells. -/
theorem size : ((range 9).sum fun m:ℕ=>(9-m)*(m+1))=165 ∧
    ((range 9).sum fun m:ℕ=>9-m)=45 := by decide +kernel
#print axioms original_loop
#print axioms resolved
end AdS4CFT3.MellinOddKKNineteenWardObservables
