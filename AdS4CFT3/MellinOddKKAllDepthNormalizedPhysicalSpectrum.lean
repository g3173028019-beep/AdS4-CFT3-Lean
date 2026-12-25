import AdS4CFT3.MellinOddKKAllBarePoleCoefficients
import AdS4CFT3.MellinOddKKAllDepthShortPhysicalTransfer
/-!
# Actual normalized tree primary at every physical charge, twist and spin

The all-depth closed bare poles and all-spin short marked Ward
transfer are assembled in a genuine well-founded decreasing
radial recursion. The original spectrum times its absolute Ward
head is exactly the leading collinear weight times this explicit
normalized algorithm. The recurrence contains no unproved
numerical ancestor or candidate data and no conditional final
primary input. All depth-dependent original finite sums remain.
-/
namespace AdS4CFT3.MellinOddKKAllDepthNormalizedPhysicalSpectrum
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer)
noncomputable section

def coefficient (p q l:ℕ):ℚ:=
    MellinOddKKAllBarePoleCoefficients.normalized p q l-
      ∑i:Fin q,∑k∈range (q-i.val+1),
        spinProduct (a₀ p) (2*l:ℕ) k*coefficient p i.val (l+k)*
          shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l)
termination_by q
decreasing_by exact i.isLt

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l*head₀ p q (2*l)=weight (a₀ p) (2*l)*coefficient p q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q IH=>
    have A:0<a₀ p:=by unfold a₀;linarith
    rw [MellinOddKKClosedProjectedRecurrence.physical p q l hp,
      div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne',
      MellinOddKKAllBarePoleCoefficients.actual hp,coefficient]
    have E:(∑i∈range q,∑k∈range (q-i+1),entry p q l i (l+k))=
        weight (a₀ p) (2*l)*∑i:Fin q,∑k∈range (q-i.val+1),
          spinProduct (a₀ p) (2*l:ℕ) k*coefficient p i.val (l+k)*
            shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l):=by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (q-i+1),entry p q l i (l+k)),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold entry
      rw [MellinOddKKAllDepthShortPhysicalTransfer.actual p i.val (l+k) (q-i.val) l hp (by omega),
        ←mul_assoc,IH i.val i.isLt (l+k),
        show 2*(l+k)=2*l+2*k by omega,MellinOddKKRelativeWeightShiftProducts.spin A]
      ring
    rw [E]
    ring

theorem spectrum_exact (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=weight (a₀ p) (2*l)*coefficient p q l/head₀ p q (2*l):=
  (eq_div_iff (MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne').mpr (actual p q l hp)

#print axioms actual
#print axioms spectrum_exact
end
end AdS4CFT3.MellinOddKKAllDepthNormalizedPhysicalSpectrum
