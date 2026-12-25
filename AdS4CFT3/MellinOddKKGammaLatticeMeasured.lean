import AdS4CFT3.MellinOddKKGammaLatticeSigns
import AdS4CFT3.MellinOddKKGammaMeasuredSpinBand
/-! # Physical fifth-triangle Gamma exclusion, with no exceptional KK charge
The finite sign theorem calls for at most four projected source rows.
The checkpoint45 fifth-triangle theorem discharges exactly the bands
shown here, not every formally fitted sixth-shell case. -/
namespace AdS4CFT3.MellinOddKKGammaLatticeMeasured
open MellinOddKKConnectedGammaObstruction (K)
open MellinOddKKGammaMeasuredSpinBand (measured_cover)
open MellinOddKKGammaLatticeSigns (exclude_ordinary exclude_translated)
theorem ordinary {l:ℕ} (spin:l≤2) (b:ℕ) :
    ¬∃k t:ℝ,K l 1 b=k*t ∧ K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 :=
  exclude_ordinary (by omega) (measured_cover (by omega)) b
theorem translated {l:ℕ} (spin:l≤1) (b:ℕ) :
    ¬∃k t:ℝ,K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 ∧ K l 4 b=6*k*t^4 :=
  exclude_translated (by omega) (measured_cover (by omega)) b
end AdS4CFT3.MellinOddKKGammaLatticeMeasured
