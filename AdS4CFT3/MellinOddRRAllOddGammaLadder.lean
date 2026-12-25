import AdS4CFT3.MellinOddRRAllOddWeight
import AdS4CFT3.MellinOddRROddSevenGammaLadder
/-!
# Exact original Gamma ladder for all physical odd RR twists

The numerator Gamma(k+r-1/2) and denominator Gamma(k+r+4)
come from the notebook's actual common double-pole Gamma
coefficient at m=7/2+r,n=3/2+k. Their recurrence identifies
the newly defined twist ladder with the original source.
-/
namespace AdS4CFT3.MellinOddRRAllOddGammaLadder
open Real
open MellinOddRRAllOddWeight (weight)
noncomputable section

theorem avoid (r k:ℕ):((k:ℝ)+r-1/2)≠0:=by
  have H:=MellinOddRROddSevenGammaLadder.denominator (k+r)
  push_cast at H
  exact H

def gammaWeight (r k:ℕ):ℝ:=
  Gamma ((k:ℝ)+3/2)*Gamma ((k:ℝ)+r-1/2)/
    (Gamma ((k:ℝ)+1)*Gamma ((k:ℝ)+r+4))

theorem step (r k:ℕ):gammaWeight (r+1) k=gammaWeight r k*((k:ℝ)+r-1/2)/((k:ℝ)+r+4):=by
  unfold gammaWeight
  push_cast
  rw [show (k:ℝ)+(r+1)-1/2=(k+r-1/2)+1 by ring,
    show (k:ℝ)+(r+1)+4=(k+r+4)+1 by ring,
    Gamma_add_one (avoid r k),Gamma_add_one (by positivity: (k:ℝ)+r+4≠0)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual (r k:ℕ):gammaWeight r k=π*(weight r k:ℝ):=by
  induction r with
  | zero=>
    unfold gammaWeight
    simpa only [Nat.cast_zero,add_zero,MellinOddRRAllOddWeight.base] using
      MellinOddRROddSevenGammaLadder.signed_ladder k
  | succ r ih=>
    rw [step,ih,weight]
    push_cast
    ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddGammaLadder
