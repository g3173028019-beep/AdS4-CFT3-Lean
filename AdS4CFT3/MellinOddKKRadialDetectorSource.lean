import AdS4CFT3.MellinOddKKRadialObservedLabels
import AdS4CFT3.MellinOddKKSixthFirstRadialRay
/-! # Attaching the measured charge-spin separation to the fixed Ward source

The all-charge first-radial rays are imported, not replayed. This
adapter is separate from the sharp algebraic resolution proof.
-/
namespace AdS4CFT3.MellinOddKKRadialDetectorSource
open MellinOddKKRadialObservedLabels (Covered detector)
theorem inputs:Covered := fun b l q h r=>
  MellinOddKKSixthFirstRadialRay.all_prefix (MellinOddKKResolvedMixingInvariants.regular b) (by omega) r
theorem unique {b c l k:ℕ} (s:l≤5) (t:k≤5) {z:ℝ}
    (one:|z-detector b l|≤1/437) (two:|z-detector c k|≤1/437) : b=c ∧ l=k :=
  MellinOddKKRadialObservedLabels.identifiable inputs s t one two
theorem sharp {ε:ℝ} (h:1/437<ε):
    ∃b:ℕ,∃z:ℝ, |z-detector b 4|<ε ∧ |z-detector b 5|<ε :=
  MellinOddKKRadialObservedLabels.sharp inputs h
end AdS4CFT3.MellinOddKKRadialDetectorSource
