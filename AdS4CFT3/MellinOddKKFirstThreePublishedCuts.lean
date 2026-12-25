import AdS4CFT3.MellinOddKKFirstThreeEinsteinTowers
import AdS4CFT3.MellinOddKKPublishedRadialTransfer
import AdS4CFT3.MellinOddKKSpinningGammaDictionary
/-!
# Published all-spin odd Einstein–Einstein cuts at twists 3, 5 and 7

The six channel vertices of the first three odd twists agree for
every integer J, not just a finite spin sample, with the corresponding
general OPE entries in the original ACR ancillary. The general
formula is used where available, independently of the finite Ward
checks. Dividing by the original free Gamma norm yields the real
spectral cut in the paper's conventions. The equality is a prediction
from published trees and GFFT data, not an independent all-spin
inversion of the pure one-loop amplitude.
-/
namespace AdS4CFT3.MellinOddKKFirstThreePublishedCuts
open MellinOddKKFirstThreeEinsteinTowers (vertex metric m b channel)
open MellinOddKKPublishedSpinTree (leading first second3)
open MellinOddKKPublishedRadialTransfer (neighboring gain)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFirstRadialSpinTransfer (transfer)

def outer:Fin 3→Fin 6:=![0,2,5]
theorem leading_all (t:Fin 3) (J:ℕ):leading t.val J=vertex J (outer t):=by
  induction J with
  | zero=>fin_cases t <;> decide +kernel
  | succ j ih=>
    rw [neighboring,ih]
    fin_cases t <;> norm_num [vertex,outer,oddCharge]
    all_goals field_simp (disch:=positivity) <;> ring

def original (J:ℕ):Fin 6→ℚ:=![leading 0 J,first 0 J,leading 1 J,second3 J,first 1 J,leading 2 J]
theorem vertices (J:ℕ) (c:Fin 6):original J c=vertex J c:=by
  fin_cases c
  · exact leading_all 0 J
  · change first 0 J=_
    rw [gain,show leading 0 J=vertex J 0 from leading_all 0 J]
    norm_num [vertex,transfer,oddCharge]
    field_simp (disch:=positivity) <;> ring
  · exact leading_all 1 J
  · change second3 J=_
    unfold second3;norm_num [vertex];ring
  · change first 1 J=_
    rw [gain,show leading 1 J=vertex J 2 from leading_all 1 J]
    norm_num [vertex,transfer,oddCharge]
    field_simp (disch:=positivity) <;> ring
  · exact leading_all 2 J

open MellinOddKKSpinningGammaDictionary (fixed odd)
open MellinOddKKSpinningFreeNorm (observed)
theorem real_cut (c:Fin 6) (l:ℕ):
    2*(original (2*l) c:ℝ)^2/
      (fixed (odd (b c)) (odd (m c))*observed (m c) (b c) (2*l))=(channel (2*l:ℕ) c:ℝ):=by
  rw [vertices,MellinOddKKSpinningGammaDictionary.full (MellinOddKKFirstThreeEinsteinTowers.labels c).1,
    MellinOddKKFirstThreeEinsteinTowers.paper c (2*l)]
  push_cast;rfl
#print axioms real_cut
end AdS4CFT3.MellinOddKKFirstThreePublishedCuts
