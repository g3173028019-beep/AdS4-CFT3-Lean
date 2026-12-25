import AdS4CFT3.ThermalHairOrderedAbsorption

/-!
# The finite effective wave potential at a hairy horizon

The term U contains a derivative of r³ D F φ'². Its boundedness at
the tip is *not* a consequence of bounded φ' alone. We use the radial
KG and its horizon force balance to show F φ''→0, even without a
pointwise value for φ'' on the horizon. This gives the explicit finite
gravitational correction 2γ D_H R³ V'_H φ'_H there.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qHairyU (g γ : ℝ) (M χ φ : ℝ→ℝ) :=
  qBFJacobiPotential γ (fun r=>Real.exp (-(χ r))) (qAF M) φ (fun r=>qBFQuarticCurvature g (φ r))

def qHairyUTip (g γ R d v p : ℝ) := d*R^2*qBFQuarticCurvature g v+2*γ*d*R^3*qPotentialD g v*p

def qHairySpeedSlope (g γ : ℝ) (M χ φ : ℝ→ℝ) (r : ℝ) :=
  Real.exp (-(χ r))*(qAFP g γ M φ r-qChiPrime γ φ r*qAF M r)

structure QHairyPhysicalTip (R h v p : ℝ) (M χ φ : ℝ→ℝ) : Prop where
  lapse : Tendsto χ (𝓝[>]R) (𝓝 h)
  black : Tendsto (qAF M) (𝓝[>]R) (𝓝 0)
  field : Tendsto φ (𝓝[>]R) (𝓝 v)
  slope : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)

theorem QHairyPhysicalTip.exterior {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (T : QHairyPhysicalTip R h v p M χ φ) (A : QArealExterior g γ R M χ φ) :
    QBFHorizonExterior R γ (Real.exp (-h)) p (qPotential g v) (qPotentialD g v)
      (fun r=>Real.exp (-(χ r))) M φ (fun r=>qPotential g (φ r)) (fun r=>qPotentialD g (φ r)) :=
  ⟨A.radius,Real.exp_ne_zero _,Real.continuous_exp.continuousAt.tendsto.comp T.lapse.neg,
    qAreal_mass_from_black T.black A.radius,T.slope,(qPotential_jet g _).continuousAt.tendsto.comp T.field,
    (show Continuous (qPotentialD g) by unfold qPotentialD; fun_prop).continuousAt.tendsto.comp T.field,A.mass,
    (qAreal_jacobi_background A).kg⟩

lemma QHairyPhysicalTip.black_deriv_limit {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (T : QHairyPhysicalTip R h v p M χ φ) (A : QArealExterior g γ R M χ φ) :
    Tendsto (qAFP g γ M φ) (𝓝[>]R) (𝓝 (qBFHorizonGradient γ R (qPotential g v))) := by
  have e:=T.exterior A
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:=((I.const_mul 2).sub ((e.mass_density.const_mul 2).div I A.radius.ne')).add
    ((e.mass.const_mul 2).div (I.pow 2) (pow_ne_zero _ A.radius.ne'))
  rw [show 2*R-2*(γ*R^2*qPotential g v)/R+2*qBFHorizonMass R/R^2=qBFHorizonGradient γ R (qPotential g v) by
    unfold qBFHorizonMass qBFHorizonGradient; field_simp [A.radius.ne']; ring] at J
  exact J

lemma QHairyPhysicalTip.lapse_slope {R γ h v p : ℝ} {M χ φ : ℝ→ℝ} (T : QHairyPhysicalTip R h v p M χ φ) :
    Tendsto (qChiPrime γ φ) (𝓝[>]R) (𝓝 (-(γ*R)*p^2)) := by
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply ((I.const_mul γ).neg.mul (T.slope.pow 2)).congr'; filter_upwards with r; unfold qChiPrime; ring

theorem qHairy_scalar_accel_tip {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R h v p M χ φ) :
    Tendsto (fun r=>qAF M r*deriv (deriv φ) r) (𝓝[>]R) (𝓝 0) := by
  have e:=T.exterior A
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have J:=e.force.sub ((((T.black_deriv_limit A).add ((T.black.const_mul 2).div I A.radius.ne')).sub
    ((T.lapse_slope (γ:=γ)).mul T.black)).mul T.slope)
  simp only [mul_zero,zero_div,add_zero,sub_zero,e.force_balance,sub_self] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with r p
  have K:=A.kg r p; unfold qArealKGValue at K
  change qPotentialD g (φ r)-(qAFP g γ M φ r+2*qAF M r/r-qChiPrime γ φ r*qAF M r)*deriv φ r=_
  unfold qAFP qAF; linarith only [K]

theorem qHairy_effective_potential_tip {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R h v p M χ φ) :
    Tendsto (qHairyU g γ M χ φ) (𝓝[>]R) (𝓝 (qHairyUTip g γ R (Real.exp (-h)) v p)) := by
  let d:=fun r=>Real.exp (-(χ r))
  have e:=T.exterior A
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:=(((e.lapse.mul (I.pow 2)).mul T.black).mul T.slope)
  have C:Continuous (qBFQuarticCurvature g):=by unfold qBFQuarticCurvature; fun_prop
  have J:=((e.lapse.mul (I.pow 2)).mul (C.continuousAt.tendsto.comp T.field)).add
    (((P.const_mul (2*γ)).add ((I.const_mul (2*γ)).mul ((e.lapse.mul (I.pow 2)).mul e.force))).mul T.slope) |>.add
      (((((I.const_mul (2*γ)).mul e.lapse).mul (I.pow 2)).mul T.slope).mul (qHairy_scalar_accel_tip A T))
  convert J.congr' ?_ using 1
  · congr 1; unfold qHairyUTip; ring
  filter_upwards [self_mem_nhdsWithin] with r p
  unfold qHairyU qBFJacobiPotential; rw [qAreal_weight_derivative A p]
  dsimp only [Function.comp_apply]; unfold qBFRadialMomentum; ring

theorem qHairy_speed_slope_jet {R g γ r : ℝ} {M χ φ : ℝ→ℝ} (A : QArealExterior g γ R M χ φ) (p : R<r) :
    HasDerivAt (qArealSpeed (fun t=>Real.exp (-(χ t))) (qAF M)) (qHairySpeedSlope g γ M χ φ r) r := by
  apply ((A.lapse r p).neg.exp.fun_mul (qMetricF_jet A p)).congr_deriv
  unfold qHairySpeedSlope; simp only [Pi.neg_apply]; ring

lemma qHairy_speed_slope_tip {R g γ h v p : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R h v p M χ φ) :
    Tendsto (qHairySpeedSlope g γ M χ φ) (𝓝[>]R)
      (𝓝 (Real.exp (-h)*qBFHorizonGradient γ R (qPotential g v))) := by
  have J:=(T.exterior A).lapse.mul ((T.black_deriv_limit A).sub ((T.lapse_slope (γ:=γ)).mul T.black))
  change Tendsto (fun r=>Real.exp (-(χ r))*(qAFP g γ M φ r-qChiPrime γ φ r*qAF M r)) _ _
  simpa only [mul_zero,sub_zero] using J

#print axioms qHairy_scalar_accel_tip
#print axioms qHairy_effective_potential_tip
end
end AdS4CFT3.Scalar.Thermal
