import AdS4CFT3.DiskQESAngularVaryingLeadingFeedbackEnergy
import AdS4CFT3.DiskQESAngularFullFeedbackLipschitz

/-!
# Full finite-ε perturbative response across actual leading states
Compose the exact leading source response, second bounded
state correction, and complete true third geometric plus
state correction at two distinct physical leading disks.
Their full ε-dependent shape difference is controlled
in actual measured energy and reconstructed height L²
norm by the actual affine state source difference. The
common physical quadratic bound enters solely through
the proved nonlinear geometric cubic stability.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def varyingLeadingFeedbackGain {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (B : ℝ) (K : DiskStateHessian) (T : DiskStateThirdForce) (eps : ℝ):ℝ :=
  eps+eps^2*‖K‖+eps^3*(5*B+‖K‖^2+‖T‖*(‖diskPhysicalHeightL2 H‖+‖diskPhysicalHeightL2 G‖)/2)

theorem actual_varying_leading_full_feedback_source_stability {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2) (A : periodicLeadingVector H P= -periodicHeightForce H P F)
    (C : periodicLeadingVector G Q= -periodicHeightForce G Q J)
    {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR g) (measuredGraphA g) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (Z : 0≤eps):
    let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D K T) eps
    let v:=periodicFeedbackShape G Q (periodicStateSecondCorrection G Q K) (periodicStateThirdCorrection G Q B0 E K T) eps
    let c:=varyingLeadingFeedbackGain H G B K T eps*‖F-J‖
    ‖u.1-v.1‖≤c ∧ ‖periodicHeightOperator H P u-periodicHeightOperator G Q v‖≤c := by
  dsimp only
  let x:=diskEnergyVector H
  let y:=diskEnergyVector G
  let z:=diskPhysicalHeightL2 H
  let w:=diskPhysicalHeightL2 G
  let a:=(periodicStateSecondCorrection H P K).1
  let b:=(periodicStateSecondCorrection G Q K).1
  let c:=(periodicStateThirdCorrection H P B0 D K T).1
  let d:=(periodicStateThirdCorrection G Q B0 E K T).1
  let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D K T) eps
  let v:=periodicFeedbackShape G Q (periodicStateSecondCorrection G Q K) (periodicStateThirdCorrection G Q B0 E K T) eps
  let q:=varyingLeadingFeedbackGain H G B K T eps*‖F-J‖
  have X:=actual_leading_physical_source_lipschitz H P G Q F J A C
  have X0:‖x-y‖≤‖F-J‖:=X.1
  have Z0:‖z-w‖≤‖F-J‖:=X.2.1
  have A0:‖a-b‖≤‖K‖*‖F-J‖:=(actual_varying_leading_second_energy_lipschitz H P G Q K).trans
    (mul_le_mul_of_nonneg_left Z0 (norm_nonneg _))
  let L:=‖K‖^2+‖T‖*(‖z‖+‖w‖)/2
  have L0:0≤L:=by unfold L;positivity
  have C0:‖c-d‖≤(5*B+L)*‖F-J‖:=
    (actual_varying_leading_third_energy_lipschitz H P G Q B0 D E K T).trans
      ((add_le_add (mul_le_mul_of_nonneg_left X0 (by positivity))
        (mul_le_mul_of_nonneg_left Z0 L0)).trans_eq (by ring))
  have W:‖u.1-v.1‖≤q:=by
    change ‖eps • x+eps^2 • a+eps^3 • c-(eps • y+eps^2 • b+eps^3 • d)‖≤_
    have R:eps • x+eps^2 • a+eps^3 • c-(eps • y+eps^2 • b+eps^3 • d)=
      eps • (x-y)+eps^2 • (a-b)+eps^3 • (c-d):=by module
    rw [R]
    have M:‖eps • (x-y)+eps^2 • (a-b)+eps^3 • (c-d)‖≤
      ‖eps • (x-y)‖+‖eps^2 • (a-b)‖+‖eps^3 • (c-d)‖:=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg Z,Real.norm_of_nonneg (sq_nonneg eps),
      Real.norm_of_nonneg (pow_nonneg Z 3)] at M
    exact M.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left X0 Z)
      (mul_le_mul_of_nonneg_left A0 (sq_nonneg eps))) (mul_le_mul_of_nonneg_left C0 (pow_nonneg Z 3))).trans_eq
        (by unfold q varyingLeadingFeedbackGain L;ring))
  exact ⟨W,(periodic_height_cross_reference_dist_bound H P G Q u v).trans W⟩

#print axioms actual_varying_leading_full_feedback_source_stability
end AdS4CFT3.DiskQES.Angular
