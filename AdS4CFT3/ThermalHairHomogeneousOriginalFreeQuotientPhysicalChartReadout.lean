import AdS4CFT3.ThermalHairHomogeneousOriginalFreeQuotientMeasuredPhysicalCoeffs
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualNormalization
import AdS4CFT3.ThermalHairHomogeneousRawAmplitudeRadiusStateChart

/-! # Named original free-quotient branch physical chart and extensive readout

Use the original qFreeState Banach germ and qHSection horizon
evaluation to identify the physical scalar tip, together with the
true R=(1−a²c)^(-1/2). Its historical amplitude a is a dimensionless
BF log coefficient, not the scalar tip. The actual physical
α=qBFAlpha R a agrees exactly with R√R a, and the physical mixed
source from κ α−β is exactly the measured source chart. This
provides the literal original-name local coordinates and readouts
for the independently checked physical Hessian proof.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

def originalFreeQuotientTipCorrection (h γ c₀:ℝ) (z:QControl):ℝ:=
  qEvH (qIGOp (qPSolve (qFreeState h γ c₀ z).1))

def originalFreeQuotientTipFactor (h γ c₀:ℝ):QControl→ℝ:=
  freeQuotientTipNormalization (qStatic 1) (originalFreeQuotientTipCorrection h γ c₀)

theorem original_free_quotient_tip_correction_C1 (h γ c₀:ℝ):
    ContDiffAt ℝ 1 (originalFreeQuotientTipCorrection h γ c₀) (0,c₀):=by
  have Y:=qFreeState_C1 h γ c₀
  have Y1:ContDiffAt ℝ 1 (fun z:QControl=>(qFreeState h γ c₀ z).1) (0,c₀):=contDiffAt_fst.comp _ Y
  have P:ContDiffAt ℝ 1 (fun z:QControl=>qPSolve (qFreeState h γ c₀ z).1) (0,c₀):=by unfold qPSolve;fun_prop
  exact qEvH.contDiff.contDiffAt.comp _ (qIGOp.contDiff.contDiffAt.comp _ P)

theorem original_free_quotient_physical_scalar_tip (h γ c₀ a c:ℝ):
    qHairField a (qFreeState h γ c₀ (a^2,c)).1 1=
      a*originalFreeQuotientTipFactor h γ c₀ (a,c):=by
  let y:=qFreeState h γ c₀ (a^2,c)
  change qStatic 1*(a*qHExt (a^2) y.1 qHorizonP)=_
  rw [qHExt_evaluate (a^2) y qHorizonP]
  unfold originalFreeQuotientTipFactor freeQuotientTipNormalization originalFreeQuotientTipCorrection qHSection
  change qStatic 1*(a*(1+a^2*qEvH (qIGOp (qPSolve y.1))))=
    a*(qStatic 1*(1+a^2*qEvH (qIGOp (qPSolve y.1))))
  ring

theorem original_free_quotient_physical_BF_alpha {R a:ℝ} (rp:0<R):
    qBFAlpha R a=R*Real.sqrt R*a:=by
  unfold qBFAlpha
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one,←Real.sqrt_eq_rpow]

theorem original_free_quotient_actual_physical_charts
    (h γ c₀ vol G κ:ℝ) {μ a c:ℝ} (mp:0<μ) (an:a≠0) (pos:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    let y:=qFreeState h γ c₀ (a^2,c)
    (qHairField a y.1 1,R)=freeQuotientPhysicalHorizonChart (originalFreeQuotientTipFactor h γ c₀) (a,c)∧
    (vol*R^2/(4*G),qBFAlpha R a)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart (a,c))∧
    (qAreaTemperature h γ R (qHairField a y.1)/(4*Real.pi),κ*qBFAlpha R a-qBFBeta R μ a y.1)=
      freeQuotientMeasuredSources (qFreeP h γ c₀) (originalFreeQuotientMeasuredGravityCoeff h γ c₀)
        (3*Real.log 2+Real.log μ) κ (a,c):=by
  let R:=freeQuotientHorizonRadius a c
  let y:=qFreeState h γ c₀ (a^2,c)
  have rp:0<R:=free_quotient_radius_pos pos
  have H:=original_free_quotient_physical_scalar_tip h γ c₀ a c
  have A:=original_free_quotient_physical_BF_alpha (a:=a) rp
  have K:=original_free_quotient_actual_areal_gravity h γ c₀ pos
  have P:=original_free_quotient_actual_BF_ratio h γ c₀ mp an pos
  have αn:qBFAlpha R a≠0:=by rw [A];exact mul_ne_zero (mul_ne_zero rp.ne' (Real.sqrt_pos.mpr rp).ne') an
  have P0:qBFBeta R μ a y.1=qBFAlpha R a*
      freeQuotientMeasuredRatio (qFreeP h γ c₀) (3*Real.log 2+Real.log μ) (a,c):=by
    apply (div_eq_iff αn).mp at P
    simpa [mul_comm] using P
  refine ⟨Prod.ext H rfl,Prod.ext rfl A,?_⟩
  apply Prod.ext
  · change qAreaTemperature h γ R (qHairField a y.1)/(4*Real.pi)=_
    rw [K]
    rfl
  · change κ*qBFAlpha R a-qBFBeta R μ a y.1=
      R*Real.sqrt R*a*(κ-freeQuotientMeasuredRatio (qFreeP h γ c₀) (3*Real.log 2+Real.log μ) (a,c))
    rw [P0,A]
    ring

#print axioms original_free_quotient_actual_physical_charts
end AdS4CFT3.Scalar.Thermal.Homogeneous
