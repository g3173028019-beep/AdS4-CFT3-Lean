import AdS4CFT3.MellinOddKKConnectedGammaObstruction
import AdS4CFT3.MellinOddKKFifthCompleteMatch
/-!
# Gamma incompatibility using only the already certified fifth triangle
The input below is the old *all-charge* Ward-primary theorem, not a
fit using two fixed-charge slices. In particular both the scalar and
spin two exclude even charge-dependent location, shape and scale at
large charge, without any new sixth-diagonal assumption.
-/
namespace AdS4CFT3.MellinOddKKGammaMeasuredSpinBand
open Filter MellinOddKKConnectedGammaObstruction
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
theorem measured_cover {q l:ℕ} (d:q+l≤5) : Covers q l := by
  intro b k hk
  have low:k+l≤5:=by omega
  rw [MellinOddKKSixthTriangle.lower _ _ _ low]
  exact MellinOddKKFifthCompleteMatch.complete (MellinOddKKResolvedMixingInvariants.regular b) low
/-- Measured without any sixth-edge source at spins J=0,2,4. -/
theorem unshifted_band {l:ℕ} (d:l≤2) :
    ∀ᶠ b in atTop, ¬∃k t:ℝ,K l 1 b=k*t ∧ K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 :=
  no_ordinary (by omega) (measured_cover (by omega))
/-- A freely varying translation is immaterial at J=0,2, since the
obstruction uses no first cumulant. J=4 at this order would require
a further sixth-diagonal input and is not counted here. -/
theorem freely_shifted_band {l:ℕ} (d:l≤1) :
    ∀ᶠ b in atTop, ¬∃k t:ℝ,K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 ∧ K l 4 b=6*k*t^4 :=
  no_translation (by omega) (measured_cover (by omega))
end
end AdS4CFT3.MellinOddKKGammaMeasuredSpinBand
