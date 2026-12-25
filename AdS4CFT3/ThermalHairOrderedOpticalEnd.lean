import AdS4CFT3.ThermalHairOpticalClock
import AdS4CFT3.ThermalHairHorizonEquation

/-!
# The actual finite-hair solution has a complete optical future end

Compact data give the one-sided lapse, field and field-gradient limits.
The mass constraint then gives the finite normal slope of F and hence
of D F. In particular no independent choice of tortoise coordinate or
unknown regular-horizon geometry is an input to the dynamical mode
test on the ordered family qTR/qTC/qTY.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qAreal_mass_from_black {R : ℝ} {M : ℝ→ℝ} (Z : Tendsto (qAF M) (𝓝[>]R) (𝓝 0))
    (P : 0<R) : Tendsto M (𝓝[>]R) (𝓝 (qBFHorizonMass R)) := by
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=(I.mul (((I.pow 2).sub_const 1).sub Z)).div_const 2
  rw [show R*(R^2-1-0)/2=qBFHorizonMass R by unfold qBFHorizonMass; ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r p
  unfold qAF qBlack; field_simp [(P.trans (show R<r from p)).ne']; ring

theorem qAreal_optical_of_physical_tip {R g γ χH φH pH : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (D : Tendsto χ (𝓝[>]R) (𝓝 χH))
    (F : Tendsto (qAF M) (𝓝[>]R) (𝓝 0)) (V : Tendsto φ (𝓝[>]R) (𝓝 φH))
    (Z : Tendsto (deriv φ) (𝓝[>]R) (𝓝 pH)) :
    QArealOpticalEnd R (fun r=>Real.exp (-(χ r))) (qAF M) := by
  let d:=fun r=>Real.exp (-(χ r))
  have c:Tendsto d (𝓝[>]R) (𝓝 (Real.exp (-χH))):=Real.continuous_exp.continuousAt.tendsto.comp D.neg
  have E:QBFHorizonExterior R γ (Real.exp (-χH)) pH (qPotential g φH) (qPotentialD g φH)
      d M φ (fun r=>qPotential g (φ r)) (fun r=>qPotentialD g (φ r)) := by
    exact ⟨A.radius,Real.exp_ne_zero _,c,qAreal_mass_from_black F A.radius,Z,
      (qPotential_jet g _).continuousAt.tendsto.comp V,
      (show Continuous (qPotentialD g) by unfold qPotentialD; fun_prop).continuousAt.tendsto.comp V,
      A.mass,(qAreal_jacobi_background A).kg⟩
  refine ⟨A.radius,fun r p=>mul_pos (Real.exp_pos _) (A.black r p),?_,?_⟩
  · intro r p
    exact (((qAreal_jacobi_background A).lapse r p).continuousAt.mul (qMetricF_jet A p).continuousAt).continuousWithinAt
  · refine ⟨_,(c.mul E.black_slope).congr' ?_⟩
    filter_upwards with r
    dsimp [qArealSpeed,d,qAF]; ring

lemma qWPV_value_limitH {R a : ℝ→ℝ} {b : ℝ} (y : ℝ→QSY) (p : 0<R b) :
    Tendsto (qWPV R a y b) (𝓝[>](R b)) (𝓝 (qPVC a y b 1)) := by
  have H:=qUAR_to_horizon p
  have T:Tendsto (qUAR (R b)) (𝓝[>](R b)) (𝓝[Icc 0 1]1):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_nhdsWithin_iff.mp H).1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h using Ioo_subset_Icc_self (qUAR_mem p h)
  exact ((qFromRatio_seed (qHairH_reg (a b) (y b).1)).trace 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp T

theorem actual_ordered_optical_end (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, QArealOpticalEnd (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) := by
  filter_upwards [qThermal_path g γ] with a P
  have h:=P.1.radius
  exact qAreal_optical_of_physical_tip P.2.self_of_nhds
    (qWPL_limitH (a:=id) γ (qTY g γ) h) (qWPM_black_limitH (a:=id) (c:=qTC g γ) g γ (qTY g γ) h)
    (qWPV_value_limitH (a:=id) (qTY g γ) h) (qWPV_deriv_limitH (a:=id) (qTY g γ) h)

#print axioms actual_ordered_optical_end
end
end AdS4CFT3.Scalar.Thermal
