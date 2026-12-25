import AdS4CFT3.ThermalHairRedshiftUV
import AdS4CFT3.ThermalHairStationTangent
import AdS4CFT3.ThermalHairPolarCurvatureBalance

/-!
# Quantitative UV control from the nonlinear compact radial solution

The compact integral equation resolves the constant term of the blackening
factor: F−r² tends to −1, precisely the curvature of the compact hyperbolic
horizon. This is not a vacuum substitution; quartic hair and the other
integration constant survive in lower orders. Strong BF traces also imply
r φ→0 and r² φ′→0, an integrable one-power gain for the Euler coefficients.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter
open scoped Topology

theorem free_coefficient_zero (γ c : ℝ) (w : QSD) :
    qEvaluate (qFreeKU γ c w) 0=c := by
  rw [qEvalP_at _ (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
  change c*16/9*(9/(16*(1+sqrt 0)))-2*(w.1*(sqrt 0*_) -γ*(qPosX 0*_*_))=c
  simp [qPosX];ring

theorem relative_curvature_offset {R : ℝ} (A : 0<R) (g γ a c : ℝ) {y : QSY}
    (Y : y=qFreeStep g γ c (a^2,y)) (T : qShapeShift R=a^2*c) :
    let m:=qAreaMass g γ (qShapeShift R) (qHairField a y.1)
    Tendsto (fun r=>qAF (qPhysM R m) r-r^2) atTop (𝓝 (-1)) := by
  let k:=qFreeKU γ c (a^2,y)
  have u:Tendsto (qUAR R) atTop (𝓝 0):=(qUAR_to_UV A).mono_right nhdsWithin_le_nhds
  have k0:Tendsto (fun r=>qEvaluate k (qUAR R r)) atTop (𝓝 c):=by
    rw [←free_coefficient_zero γ c (a^2,y)]
    exact (qEvaluate_cont k).continuousAt.tendsto.comp u
  have lim:=(((((tendsto_const_nhds (x:=(1:ℝ))).sub u).mul_const (a^2)).mul k0).sub_const 1).const_mul (R^2)
  have K:R^2*((1-0)*a^2*c-1) = -1:=by
    rw [sub_zero,one_mul,←T];unfold qShapeShift;field_simp [A.ne'];ring
  apply (show Tendsto (fun r=>R^2*((1-qUAR R r)*a^2*qEvaluate k (qUAR R r)-1)) atTop (𝓝 (-1)) by simpa only [K] using lim).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have rn: r≠0:=(A.trans e).ne'
  have H:=qRelative_black A g γ a c Y T e
  dsimp only at H
  rw [qEvalP_at _ (Ioo_subset_Icc_self (qUAR_mem A e))]
  unfold qUAR at H ⊢;dsimp only [k]
  field_simp [rn] at H ⊢
  linear_combination -H

theorem bf_log_over_sqrt {μ : ℝ} (M : 0<μ) :
    Tendsto (fun r=>qCutScaleLog μ r/r^(1/2:ℝ)) atTop (𝓝 0) := by
  have h:=(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have e:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  apply (show Tendsto (fun r : ℝ=>log r/r^(1/2:ℝ)-log μ*(r^(1/2:ℝ))⁻¹) atTop (𝓝 0) by
    simpa only [Pi.div_def,Function.comp_apply,mul_zero,sub_zero] using h.sub (e.const_mul (log μ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
  unfold qCutScaleLog;rw [Real.log_div p.ne' M.ne',sub_div,div_eq_mul_inv (Real.log μ)]

theorem bf_power_improvement {μ : ℝ} {φ : ℝ→ℝ} {v : QBFTrace} (m : 0<μ) (B : QBFScalarTraceAt μ φ v) :
    Tendsto (fun r=>r*φ r) atTop (𝓝 0) ∧ Tendsto (fun r=>r^2*deriv φ r) atTop (𝓝 0) := by
  have X:=qBFTrace_normalized m B.response
  have bm:=(B.slope_limit m).mul (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)))
  have split (r : ℝ) (p : 0<r) : r^(3/2:ℝ)=r*r^(1/2:ℝ):=by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add p,Real.rpow_one]
  have fx:Tendsto (fun r=>r*φ r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>qBFScaledX φ r/qCutScaleLog μ r*(qCutScaleLog μ r/r^(1/2:ℝ))) atTop (𝓝 0) by
      simpa only [mul_zero] using X.mul (bf_log_over_sqrt m)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop m).eventually (eventually_ne_atTop 0)] with r p n
    unfold qBFScaledX;rw [split r p];field_simp [n,(Real.rpow_pos_of_pos p _).ne']
  refine ⟨fx,?_⟩
  apply (show Tendsto (fun r=>qBFScaledY φ r*(r^(1/2:ℝ))⁻¹-(3/2)*(r*φ r)) atTop (𝓝 0) by
    simpa only [Function.comp_def,mul_zero,sub_zero] using bm.sub (fx.const_mul (3/2:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
  unfold qBFScaledY qBFScaledX;rw [split r p];field_simp [(Real.rpow_pos_of_pos p _).ne'] <;> ring

#print axioms relative_curvature_offset
#print axioms bf_power_improvement
end AdS4CFT3.Scalar.Thermal.Polar.UV
