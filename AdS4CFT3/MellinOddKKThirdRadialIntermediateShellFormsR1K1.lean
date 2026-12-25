import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellForms
/-! Exact intermediate physical depth-three shell r=1, target spin J−2. -/
namespace AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR1K1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKThirdRadialInverseForm (read shell)
open MellinOddKKThirdRadialObservationForms (value v10 v11 v12 v13 v14)
open MellinOddKKThirdRadialIntermediateShellForms (read11 shell11)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
theorem normalized {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:6≤J):
    MellinOddKKThirdRadialInverseForm.read A J 1 1=read11 A J:=by
  have A0:0<A:=by linarith
  have J0:(6:ℚ)≤J:=by exact_mod_cast hJ
  unfold MellinOddKKThirdRadialInverseForm.read read11
  norm_num [value,v10,v11,v12,v13,v14,poch,sum_range_succ,Nat.choose_succ_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem physical {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:6≤J):
    shell A J 1 1=shell11 A J:=by
  have A0:0<A:=by linarith
  have J0:(6:ℚ)≤J:=by exact_mod_cast hJ
  unfold shell
  rw [normalized hA hJ]
  unfold clipped
  rw [ite_eq_left (by omega)]
  unfold MellinOddKKGeneralRadialEnvelopeFactor.closed radialFactor scaleFactor
  norm_num only [show (2:ℕ)*3=6 by decide]
  try dsimp only
  simp only [Nat.cast_sub hJ]
  norm_num [read11,shell11,poch,Nat.descFactorial_succ]
  simp only [Nat.cast_sub (by omega:1≤J),Nat.cast_sub (by omega:2≤J),
    Nat.cast_sub (by omega:3≤J)]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms physical
end
end AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR1K1
