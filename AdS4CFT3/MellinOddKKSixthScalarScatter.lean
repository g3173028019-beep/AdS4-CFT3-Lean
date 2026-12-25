import AdS4CFT3.MellinOddKKSixthR6Charges0
import AdS4CFT3.MellinOddKKSixthR6Charges4
import AdS4CFT3.MellinOddKKSixthR6Charges8
import AdS4CFT3.MellinOddKKSixthR6Charges12
import AdS4CFT3.MellinOddKKSixthR6Charges16
import AdS4CFT3.MellinOddKKSixthR6Charges20
import AdS4CFT3.MellinOddKKSixthR6Charges24
import AdS4CFT3.MellinOddKKSixthR6Charges28
import AdS4CFT3.MellinOddKKSixthR6Charges32
import AdS4CFT3.MellinOddKKSixthR6Charges36
import AdS4CFT3.MellinOddKKSixthR6Charges44
import AdS4CFT3.MellinOddKKSixthSharedDenominator
/-!
# The complete degree-43 scalar mesh without touching the omitted charge gap

Forty consecutive original residues and four stored out-of-band
residues give 44 distinct regular charge positions, which already
suffice for the scalar undivided Ward equation. The four missing
positions in the contiguous indexing need not be regenerated when
restoring an archive. This is the node half of the global result;
the seven kinematical numerator envelope components remain separate.
-/
namespace AdS4CFT3.MellinOddKKSixthScalarScatter
open Finset
open MellinChargeFactoredPoles (Sheet Roots)
open MellinOddKKSixthSharedDenominator (Envelope numerator)
open MellinOddKKSixthNewtonBudget (score)
open MellinOddKKSixthTriangle (table model valuation)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKTriangularReplay (cell)
def slots:Finset ℕ:=range 40 ∪ Ico 44 48
def points:Finset ℚ:=slots.image (fun i:ℕ=>(i:ℚ)+2)
theorem count:points.card=44:=by decide +kernel

theorem low (a:meshPoint table 6 0 1) (b:meshPoint table 6 0 45):interval table 6 0 0 40:=
    (concatenate (MellinOddKKSixthR6Charges0.checked a b) (concatenate (MellinOddKKSixthR6Charges4.checked a b) (concatenate (MellinOddKKSixthR6Charges8.checked a b) (concatenate (MellinOddKKSixthR6Charges12.checked a b) (concatenate (MellinOddKKSixthR6Charges16.checked a b) (concatenate (MellinOddKKSixthR6Charges20.checked a b) (concatenate (MellinOddKKSixthR6Charges24.checked a b) (concatenate (MellinOddKKSixthR6Charges28.checked a b) (concatenate (MellinOddKKSixthR6Charges32.checked a b) (MellinOddKKSixthR6Charges36.checked a b))))))))))

theorem available (a:meshPoint table 6 0 1) (b:meshPoint table 6 0 45):
    ∀i∈slots,meshPoint table 6 0 i:=by
  intro i hi
  rcases mem_union.mp hi with h|h
  · simpa using low a b (⟨i,mem_range.mp h⟩:Fin 40)
  · obtain ⟨left,right⟩:=mem_Ico.mp h
    have r:=MellinOddKKSixthR6Charges44.checked a b (⟨i-44,by omega⟩:Fin 4)
    change meshPoint table 6 0 (44+(i-44)) at r
    rwa [show 44+(i-44)=i by omega] at r

theorem enough {D:Roots} (E:Envelope D 43 6 0) (a:meshPoint table 6 0 1)
    (b:meshPoint table 6 0 45) {p:ℚ} (hp:1<p):cell p (table p) 6 0=table p 6 0:=by
  let T:Sheet:=⟨D,43,1,(score 6 0).value,numerator E⟩
  have equation (x:ℚ) (hx:1<x):T.value x=(cell x (table x) 6 0-table x 6 0)*MellinOddKKChargeReadout.head₀ x 6 0:=by
    change (score 6 0).value x=_
    rw [MellinOddKKSixthNewtonBudget.raw,MellinOddKKUndividedWardScore.numerator model table valuation hx]
  have mass:T.cap<points.card:=by rw [count];change 43<44;decide
  have Z:=MellinChargeRayCertificate.zero_from_samples T points mass (by
    intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have I:1<(i:ℚ)+2:=by linarith [Nat.cast_nonneg (α:=ℚ) i]
    refine ⟨I,?_⟩;rw [equation _ I]
    have H:=available a b i hi
    unfold meshPoint at H;rw [MellinOddKKHigherRowCertificate.trial_exact] at H;push_cast at H
    rw [H,sub_self,zero_mul])
  have B:MellinChargeRayCertificate.boundary T≤1:=max_le le_rfl E.regular
  have n:=Z p (B.trans_lt hp);rw [equation p hp] at n
  exact sub_eq_zero.mp ((mul_eq_zero.mp n).resolve_right (MellinOddKKUndividedWardScore.no_head_zero hp 6 0))
#print axioms enough
end AdS4CFT3.MellinOddKKSixthScalarScatter
