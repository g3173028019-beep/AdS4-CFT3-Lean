import AdS4CFT3.MellinOddKKFactoredLiveMark
import AdS4CFT3.MellinOddKKFiniteEnvelopeInverse
import AdS4CFT3.MellinOddKKRadialShellPrunedTransfer
/-!
# Normalize and project each retained original radial shell independently

At shell r the marked spin cap is M=J−2r and depth D=d−r.
Its lower spin M−2D equals the full band lower endpoint.
The entire absolute envelope and radial normalization factor
are evaluated once for this shell. The remaining signed inverse
acts on its smaller marked-polynomial denominator only.
-/
namespace AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFactoredLiveMark (angular)
open MellinOddKKMarkedCollinearPolynomial (envelope)
open MellinOddKKPhysicalWardSpinBand (projected)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest)
open MellinOddKKFiniteEnvelopeInverse (column inverse)
open MellinOddKKClosedCollinearProjection (project linear)
noncomputable section

def observed (z:ℚ) (M D x:ℕ):ℚ:=
  let A:=z+D;let s:=M-2*D
  angular A (z-1/2) z s M M D x/poch (2*(A+s)+x) (M-s)

def readout (z:ℚ) (M D L:ℕ):ℚ:=
  inverse (z+D) (M-2*D) L (observed z M D)

theorem column_exact {z:ℚ} (hz:0<z) (M D:ℕ):
    (fun n=>projected M D n z (z-1/2) (z+D))=
      (fun n=>lowest z M D*column (z+D) (M-2*D) (observed z M D) n):=by
  let A:=z+D;let s:=M-2*D
  have A0:0<A:=by unfold A;positivity
  funext n
  by_cases h:s≤n
  · rw [MellinOddKKDescendantTaylorPolynomial.polynomial A0 (z-1/2) z s M M D n (by unfold s;omega) (by omega) h]
    rw [MellinOddKKMarkedScalarAtDepth.angular_exact]
    have H:=MellinOddKKDepthNormalizedColumn.common_envelope hz M D (n-s)
    change envelope A s M (s+(n-s))=lowest z M D*kernel A s (s+(n-s))/
      poch (2*(A+s)+(n-s:ℕ)) (M-s) at H
    rw [Nat.add_sub_of_le h] at H
    rw [H,←MellinOddKKFactoredLiveMark.angular_exact A (z-1/2) z s M M D (n-s) rfl]
    unfold column observed
    change _=lowest z M D*(if s≤n then kernel A s n*(angular A (z-1/2) z s M M D (n-s)/poch (2*(A+s)+(n-s:ℕ)) (M-s)) else 0)
    rw [ite_eq_left h];ring
  · unfold column
    rw [ite_eq_right h,mul_zero]
    unfold projected
    apply sum_eq_zero;intro j hj
    rw [ite_eq_left (by have:=mem_range.mp hj;unfold s at h;omega)]

theorem projection {z:ℚ} (hz:1/2<z) (M D L:ℕ):
    project (z+D) (fun n=>projected M D n z (z-1/2) (z+D)) L=
      lowest z M D*readout z M D L:=by
  rw [column_exact (by linarith) M D,linear]
  unfold readout
  rw [MellinOddKKFiniteEnvelopeInverse.exact (by linarith [Nat.cast_nonneg (α:=ℚ) D])]

#print axioms projection
end
end AdS4CFT3.MellinOddKKPrunedShellNormalizedReadout
