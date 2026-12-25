import AdS4CFT3.MellinProtectedDerivativeMatching
import AdS4CFT3.MellinD6Spectrum
/-! # Connect the newly determined action to the archived all-even-spin Barnes projector -/
namespace AdS4CFT3.MellinProtectedDerivativeSpectrumBridge
open MellinProtectedDerivativeMatching (Level Observations reduced)
open MellinKOneFiniteContactFrame (Coeff gamma0 gamma2)
noncomputable section
def inferred (a:Coeff) (j:ℕ):ℚ:=if j=0 then gamma0 a else if j=2 then gamma2 a else 0

theorem matches (r:Level) (a:Coeff) (data:Observations r a) (j:ℕ):
    inferred a j=MellinD6Spectrum.shift j:=by
  have V:=MellinProtectedDerivativeTreeFrame.predicted_spins a ((reduced r a).1 data)
  simp only [inferred,MellinD6Spectrum.shift,V.1,V.2.1]

theorem original_barnes (r:Level) (a:Coeff) (data:Observations r a) (j:ℕ) (even:Even j):
    MellinLongSpectrum.conversion j*(inferred a j:ℝ)=(MellinD6Tree.raw j:ℝ):=by
  rw [matches r a data]
  exact MellinD6Spectrum.all_spins j even
#print axioms original_barnes
end
end AdS4CFT3.MellinProtectedDerivativeSpectrumBridge
