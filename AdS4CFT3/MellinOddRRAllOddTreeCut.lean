import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
import AdS4CFT3.MellinOddKKSpinningFreeNorm
import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Actual charge-resolved pure Einstein-square tree cut

At odd twist τ=3+2r, all charge channels b=0,...,r
have original mixed tree insertion gravity(b)*spectrum
at depth r-b and spin J=2l. Their square divided by
the actual spinning generalized-free Gram norm gives
the independent pure Einstein DD cut. No RR loop source
enters its definition.
-/
namespace AdS4CFT3.MellinOddRRAllOddTreeCut
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFiniteTwistCutFrame (gravity free)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section

def vertex (r b l:ℕ):ℚ:=gravity b*spectrum (2*(b:ℚ)+3) (r-b) l

def prediction (r l:ℕ):ℚ:=2*∑b∈range (r+1),(vertex r b l)^2/spin r b (2*l)

theorem zero (l:ℕ):prediction 0 l=
    2*(gravity 0*spectrum 3 0 l)^2/spin 0 0 (2*l):=by
  unfold prediction vertex
  norm_num <;> ring

theorem one (l:ℕ):prediction 1 l=
    2*((gravity 0*spectrum 3 1 l)^2/spin 1 0 (2*l)+
      (gravity 1*spectrum 5 0 l)^2/spin 1 1 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

theorem vertex3_first (l:ℕ):
    spectrum 3 1 l=spectrum 3 0 l*MellinOddKKFirstRadialPublishedFactor.published (2*l:ℕ) 3:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

#print axioms vertex3_first
end
end AdS4CFT3.MellinOddRRAllOddTreeCut
