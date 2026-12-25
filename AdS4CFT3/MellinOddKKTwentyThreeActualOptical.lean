import AdS4CFT3.MellinOddKKTwentyThreeNineSpectrum
import AdS4CFT3.MellinOddKKTwentyThreeSevenSpectrum
import AdS4CFT3.MellinOddKKTwentyThreeProjected5Spectrum
import AdS4CFT3.MellinOddKKTwentyThreeProjected3Spectrum
import AdS4CFT3.MellinOddKKTwentyThreePublishedMeasureBridge
/-!
# The complete physical τ23 odd mixed optical cut

Four new charge triangles attach to the independent absolute
one-loop result. Lower external p=3,5 use the new closed projected
Ward source; p=7,9 use the original analytic band residuals.
The larger charges remain within the already measured sixth
triangle. The earlier named evidence is explicit rather than
silently invoking a candidate table. All finite charge detectors
then follow from the eleven individually normalized strengths.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeActualOptical
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKTwentyThreePublishedMeasureBridge (scalar readout entry lift cut_value)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKTwentyThreeCandidateMeasure (mass originalLoop share detector)
noncomputable section

abbrev Higher:=∀b:ℕ,3≤b→b≤10→∀q l,q+l≤6→
  spectrum (oddCharge b) q l=MellinOddKKSixthTriangle.table (oddCharge b) q l

def truth (b q:ℕ):ℚ:=spectrum (oddCharge b) q 0

theorem true_readout (old:Earlier) (H:Higher) {b:ℕ} (B:b≤10):
    truth b (10-b)=scalar b (10-b):=by
  unfold truth scalar readout
  by_cases e:b=0
  · subst b;rw [show oddCharge 0=3 by norm_num [oddCharge],ite_eq_left rfl]
    exact MellinOddKKTwentyThreeProjected3Spectrum.physical old _ _ (by decide)
  by_cases one:b=1
  · subst b;rw [show oddCharge 1=5 by norm_num [oddCharge],ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_left rfl]
    exact MellinOddKKTwentyThreeProjected5Spectrum.physical old _ _ (by decide)
  by_cases two:b=2
  · subst b;rw [show oddCharge 2=7 by norm_num [oddCharge],ite_eq_right (show (2:ℕ)≠0 by decide),
      ite_eq_right (show (2:ℕ)≠1 by decide),ite_eq_left rfl]
    exact MellinOddKKTwentyThreeSevenSpectrum.physical old _ _ (by decide)
  by_cases three:b=3
  · subst b;rw [show oddCharge 3=9 by norm_num [oddCharge],ite_eq_right (show (3:ℕ)≠0 by decide),
      ite_eq_right (show (3:ℕ)≠1 by decide),ite_eq_right (show (3:ℕ)≠2 by decide),ite_eq_left rfl]
    apply MellinOddKKTwentyThreeNineSpectrum.physical _ _ _ (by decide)
    intro q l Q;have V:=H 3 (by decide) (by decide) q l Q
    rwa [show oddCharge 3=9 by norm_num [oddCharge]] at V
  rw [ite_eq_right e,ite_eq_right one,ite_eq_right two,ite_eq_right three]
  exact H b (by omega) B _ _ (by omega)

theorem actual_mass (old:Earlier) (H:Higher) {b:ℕ} (B:b≤10):
    tree truth 10 b=mass b:=by
  rw [←entry ⟨b,show b<11 by omega⟩]
  unfold tree;rw [true_readout old H B]

theorem cut (old:Earlier) (H:Higher):∑b∈range 11,tree truth 10 b=loop 10:=
  lift truth (fun b=>true_readout old H (by have:=b.isLt;omega))

theorem all_detectors (old:Earlier) (H:Higher) (f:ℚ→ℚ):
    (∑b∈range 11,tree truth 10 b*f (charge 10 b))=
      loop 10*∑b∈range 11,share b*f (charge 10 b):=by
  rw [cut_value]
  have C (b:ℕ):MellinOddKKTwentyThreeCandidateMeasure.charge b=charge 10 b:=by
    unfold charge MellinOddKKTwentyThreeCandidateMeasure.charge;norm_num
  have V:=detector f;simp_rw [C] at V
  rw [←V];apply sum_congr rfl;intro b hb
  rw [actual_mass old H (by have:=mem_range.mp hb;omega)]

#print axioms cut
#print axioms all_detectors
end
end AdS4CFT3.MellinOddKKTwentyThreeActualOptical
