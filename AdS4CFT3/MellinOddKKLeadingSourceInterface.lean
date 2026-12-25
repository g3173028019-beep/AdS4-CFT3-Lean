import AdS4CFT3.MellinOddKKCollinearSourceRecovery
import AdS4CFT3.MellinOddKKContinuousCollinearColumn
/-!
# Isolate the historical contour input from the new all-spin block proof

The input is an explicitly named *inverse* to the regular collinear
transform together with the projected source and its even/odd rules.
The output is about the source-subtracted Mack primary itself. The
absolute Ward head is never suppressed. This interface is independent
of the expensive historical optical branch of the import graph.
-/
namespace AdS4CFT3.MellinOddKKLeadingSourceInterface
open MellinOddKKChargeReadout (a₀ head₀ block₀ source₀ spectrum)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCollinearSourceRecovery (expand recover actual_row)
noncomputable section

theorem all {p:ℚ} (inv:(ℕ→ℚ)→ℕ→ℚ) (primary:ℕ→ℚ)
    (left:∀v,inv (expand (a₀ p) v)=v)
    (odd:∀l,(inv (source₀ p 0)) (2*l+1)=0)
    (absolute:∀l,(inv (source₀ p 0)) (2*l)=primary (2*l)*head₀ p 0 (2*l))
    (head:∀l,head₀ p 0 (2*l)≠0)
    (blocks:∀J n,block₀ p 0 J 0 n=head₀ p 0 J*kernel (a₀ p) J n) (l:ℕ):
    spectrum p 0 l=primary (2*l):=by
  rw [actual_row p (inv (source₀ p 0)) odd blocks head (recover (a₀ p) inv left (source₀ p 0)) l,
    absolute,mul_div_cancel_right₀ _ (head l)]

#print axioms all
end
end AdS4CFT3.MellinOddKKLeadingSourceInterface
