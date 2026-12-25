import AdS4CFT3.MellinOddKKAllDepthPolarizedRatioArithmetic
import AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacentGravity
import AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacentContact
import AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacentSpectrum
import AdS4CFT3.MellinOddRRAllOddTreeCutPositive
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Actual outer-charge Einstein/contact non-collinearity at all odd twists

At shell m=n+1 the two highest physical charges have true q=0
and q=1 Einstein spectra. The original gravity vertex, original
R⁴ contact vertex, and ordinary factorial/half-factorial ladders
give a strict exact ratio (6n+19)/(6n+15) of their Einstein/contact
ratios. No higher inward unknown, RR loop fit or finite-charge
Gram observation enters this all-depth rank witness.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
open MellinOddKKFiniteTwistCutFrame (f h gravity contact contactShell)
open MellinOddKKChargeReadout (spectrum)
open MellinOddRRAllOddTreeCutPositive (gravity_ne)
noncomputable section

theorem distinct_ratio (n:ℕ):
    (E (n+1) n*contact (n+1) (n+1))*(6*(n:ℚ)+15)=
      (E (n+1) (n+1)*contact (n+1) n)*(6*(n:ℚ)+19):=by
  rw [penultimate,outer,gravity_step,contact_step]
  exact MellinOddKKAllDepthPolarizedRatioArithmetic.exact n (gravity n) (contact (n+1) n)

theorem independent (n:ℕ):
    E (n+1) n*contact (n+1) (n+1)≠E (n+1) (n+1)*contact (n+1) n:=by
  intro H
  have C:=distinct_ratio n
  rw [H] at C
  have N:E (n+1) (n+1)*contact (n+1) n≠0:=by
    rw [outer]
    exact mul_ne_zero (gravity_ne _) (contact_ne _ _)
  have T:=mul_left_cancel₀ N C
  linarith

#print axioms independent
end
end AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
