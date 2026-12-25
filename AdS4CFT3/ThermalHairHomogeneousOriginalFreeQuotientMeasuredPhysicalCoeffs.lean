import AdS4CFT3.ThermalQuotientFirstSmooth
import AdS4CFT3.ThermalQuotientFirstData
import AdS4CFT3.ThermalQuotientCanonicalFreeEnergy
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredGravityConstruction
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredSourceDet

/-! # Named historical original free-quotient source coefficients

This is the direct original-name adapter to qFreeState and
qFreeP, rather than a new hypothetical thermal branch.
Use the historical C¹ implicit Banach solution, the exact
qLSection and qVSection horizon lapse and potential,
true qAreaTemperature, actual qBFAlpha and qBFBeta, and
the original positive qCanonicalQuartic. The actual scalar
and shape coefficients meet the hypotheses of the measured
source determinant and scalar-curvature sign theorems.
This adapter's historical imports are deliberately narrow
at the source level; building their existing deep closure is
separate from the independently verified new sign core.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

def originalFreeQuotientNormalizedLapse (h γ c₀:ℝ) (z:QControl):ℝ:=
  qLSection γ (z.1,qFreeState h γ c₀ z)

def originalFreeQuotientNormalizedPotential (h γ c₀:ℝ) (z:QControl):ℝ:=
  qVSection h γ (z.1,qFreeState h γ c₀ z)

def originalFreeQuotientMeasuredGravityCoeff (h γ c₀:ℝ):QControl→ℝ:=
  freeQuotientConstructedGravityCoeff
    (originalFreeQuotientNormalizedLapse h γ c₀) (originalFreeQuotientNormalizedPotential h γ c₀)

theorem original_free_quotient_normalized_horizon_C1 (h γ c₀:ℝ):
    ContDiffAt ℝ 1 (originalFreeQuotientNormalizedLapse h γ c₀) (0,c₀)∧
      ContDiffAt ℝ 1 (originalFreeQuotientNormalizedPotential h γ c₀) (0,c₀):=by
  let y:=qFreeState h γ c₀
  let w:QControl→QSD:=fun z=>(z.1,y z)
  have C:ContDiffAt ℝ 1 w (0,c₀):=contDiffAt_fst.prodMk (qFreeState_C1 h γ c₀)
  have T:=qSection_smooth h γ (y (0,c₀))
  exact ⟨T.1.comp (0,c₀) C,T.2.1.comp (0,c₀) C⟩

theorem original_free_quotient_measured_gravity_C1 (h γ c₀:ℝ):
    ContDiffAt ℝ 1 (originalFreeQuotientMeasuredGravityCoeff h γ c₀) (0,c₀):=
  free_quotient_constructed_gravity_C1 (original_free_quotient_normalized_horizon_C1 h γ c₀).1
    (original_free_quotient_normalized_horizon_C1 h γ c₀).2

theorem original_free_quotient_measured_gravity_slice (h γ c₀ c:ℝ):
    originalFreeQuotientMeasuredGravityCoeff h γ c₀ (0,c)=2*c+γ*(1+4*qShapeOverlap):=by
  unfold originalFreeQuotientMeasuredGravityCoeff
  rw [free_quotient_constructed_gravity_bald_slice,originalFreeQuotientNormalizedLapse,
    originalFreeQuotientNormalizedPotential,qLSection_zero,qVSection_zero]
  have e:=shape_temperature_reciprocity γ
  unfold qTemperatureCoeff at e
  linarith

theorem original_free_quotient_actual_areal_gravity
    (h γ c₀:ℝ) {a c:ℝ} (pos:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    let y:=qFreeState h γ c₀ (a^2,c)
    qAreaTemperature h γ R (qHairField a y.1)
      =freeQuotientMeasuredGravity (originalFreeQuotientMeasuredGravityCoeff h γ c₀) (a,c):=by
  let R:=freeQuotientHorizonRadius a c
  let y:=qFreeState h γ c₀ (a^2,c)
  change qAreaTemperature h γ R (qHairField a y.1)=
    2+a^2*originalFreeQuotientMeasuredGravityCoeff h γ c₀ (a^2,c)
  calc
    _=freeQuotientNormalizedHawkingGravity (originalFreeQuotientNormalizedLapse h γ c₀)
        (originalFreeQuotientNormalizedPotential h γ c₀) (a^2,c):=by
      unfold qAreaTemperature
      rw [qHair_hlapse γ a y,mul_assoc 2 γ,qHair_hpotential h γ a y]
      unfold freeQuotientNormalizedHawkingGravity originalFreeQuotientNormalizedLapse originalFreeQuotientNormalizedPotential
      simp [R,freeQuotientHorizonRadius,y,div_eq_mul_inv]
    _=_:=free_quotient_constructed_gravity_readout
      (originalFreeQuotientNormalizedLapse h γ c₀) (originalFreeQuotientNormalizedPotential h γ c₀) pos

theorem original_free_quotient_measured_ratio_C1 (h γ c₀:ℝ):
    ContDiffAt ℝ 1 (qFreeP h γ c₀) (0,c₀):=
  qReadHair.contDiff.contDiffAt.comp (0,c₀) (qFreeState_C1 h γ c₀)

theorem original_free_quotient_actual_BF_ratio
    (h γ c₀:ℝ) {μ a c:ℝ} (mp:0<μ) (an:a≠0) (pos:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    let y:=qFreeState h γ c₀ (a^2,c)
    qBFBeta R μ a y.1/qBFAlpha R a=
      freeQuotientMeasuredRatio (qFreeP h γ c₀) (3*Real.log 2+Real.log μ) (a,c):=by
  let R:=freeQuotientHorizonRadius a c
  let y:=qFreeState h γ c₀ (a^2,c)
  have rp:0<R:=free_quotient_radius_pos pos
  have e:qHairP a y.1 0=a^3*qFreeP h γ c₀ (a^2,c):=by
    unfold qHairP qFreeP qReadHair qReadZ qPSolve
    rw [qEvaluate_apply _ qUZero]
    rfl
  have logR:Real.log R = -Real.log (1-a^2*c)/2:=by
    change Real.log (Real.sqrt (1-a^2*c))⁻¹=_
    rw [Real.log_inv,Real.log_sqrt pos.le]
    ring
  unfold qBFBeta qBFAlpha freeQuotientMeasuredRatio freeQuotientSquareControl
  rw [e,Real.log_div rp.ne' mp.ne',logR]
  field_simp [an,(Real.rpow_pos_of_pos rp (3/2:ℝ)).ne'] <;> ring

theorem original_free_quotient_actual_source_minor_positive
    {h γ:ℝ} (hp:0≤h) (gp:0<γ) (c₀:ℝ):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),0<freeQuotientTemperatureRatioMinor
      (qFreeP h γ c₀) (originalFreeQuotientMeasuredGravityCoeff h γ c₀) z.1 z.2:=by
  have B:0<qBareFourth h γ-γ*(1+4*qShapeOverlap)^2/4:=by
    have e:=qCanonicalQuartic_pos hp gp
    unfold qCanonicalQuartic at e
    unfold qBareFourth
    nlinarith only [e]
  exact actual_canonical_quartic_positive_minor B (original_free_quotient_measured_ratio_C1 h γ c₀)
    (original_free_quotient_measured_gravity_C1 h γ c₀) (qFreeP_slice h γ c₀)
    (Eventually.of_forall (original_free_quotient_measured_gravity_slice h γ c₀))

#print axioms original_free_quotient_actual_BF_ratio
#print axioms original_free_quotient_actual_areal_gravity
#print axioms original_free_quotient_actual_source_minor_positive
end AdS4CFT3.Scalar.Thermal.Homogeneous
