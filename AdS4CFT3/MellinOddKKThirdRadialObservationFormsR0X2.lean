import AdS4CFT3.MellinOddKKThirdRadialObservationForms
/-! Actual third-depth normalized shell r=0, Taylor displacement x=2.
This identity evaluates only the original finite marked polynomial. -/
namespace AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKThirdRadialAngularForm (form closedCoeff)
open MellinOddKKThirdRadialMarkedCoefficients (c0 c1 c2 c3 c4 c5 c6)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKThirdRadialObservationForms (v02)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
theorem exact {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:6≤J):
    form A J 0 2/poch (2*(A+J-3)+2) 6=v02 A J:=by
  have A0:0<A:=by linarith
  have J0:(6:ℚ)≤J:=by exact_mod_cast hJ
  unfold form v02
  norm_num [closedCoeff,c0,c1,c2,c3,c4,c5,c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,B,poch,sum_range_succ,Nat.descFactorial_succ,Nat.choose_succ_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialObservationFormsR0X2
