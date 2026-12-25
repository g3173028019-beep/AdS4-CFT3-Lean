import AdS4CFT3.D4FluxM2TorusCollapseCurvature
import AdS4CFT3.D4FluxM2TorusSquareCharts

/-! # Two-end regular chart adapted to the shrinking giant torus

Map a fixed angle interval to the entire moving log-radius interval by
x=l+h(1−cos t), h=(u−l)/2. Its Jacobian is exactly
sqrt((x−l)(u−x)). The transformed physical Noether density is therefore
the smooth numerator divided by the square root of the two-ended
curvature factor. This formula is not evaluated by dividing by zero at
either equator; the two endpoints have zero integration measure. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCosineChart
open Real Set MeasureTheory
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusCollapseCurvature (curvature gauge actual_positive)
open D4FluxM2TorusFoldIntegrability (F)
open D4FluxM2TorusCanonicalDensities (jNum paired both_J)
open D4FluxM2TorusNoether (J)
open D4FluxM2TorusFiniteCharges (charge)
open D4FluxM2TorusTopology (Window half half_pos)
open D4FluxM2TorusSmoothSheets (height)
def coord {w C:ℝ} (W:Window w C) (t:ℝ):ℝ:=W.lo+half W*(1-cos t)
def jac {w C:ℝ} (W:Window w C) (t:ℝ):ℝ:=half W*sin t
def resolved {w C:ℝ} (W:Window w C) (t:ℝ):ℝ:=
  2*jNum w C (coord W t)/sqrt (gauge w C W.lo W.hi (coord W t))
def sample (w C x ξ:ℝ):ℝ:=2*jNum w C x/sqrt (-curvature w C ξ/2)
theorem jet {w C:ℝ} (W:Window w C) (t:ℝ):HasDerivAt (coord W) (jac W t) t := by
  convert (((Real.hasDerivAt_cos t).const_sub 1).const_mul (half W)).const_add W.lo using 1 <;> first |rfl|(unfold jac;ring)
theorem ends {w C:ℝ} (W:Window w C):coord W 0=W.lo ∧ coord W π=W.hi := by
  constructor
  · simp [coord]
  · rw [coord,cos_pi,half];ring
theorem interior {w C t:ℝ} (W:Window w C) (ht:t∈Ioo 0 π):coord W t∈Ioo W.lo W.hi := by
  have A:=Real.strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) (show t∈Icc 0 π from ⟨ht.1.le,ht.2.le⟩) ht.1
  have B:=Real.strictAntiOn_cos (show t∈Icc 0 π from ⟨ht.1.le,ht.2.le⟩) (right_mem_Icc.mpr pi_pos.le) ht.2
  rw [cos_zero] at A;rw [cos_pi] at B
  have H:=half_pos W
  have up:half W*(1-cos t)<half W*2:=mul_lt_mul_of_pos_left (by linarith) H
  exact ⟨lt_add_of_pos_right _ (mul_pos H (sub_pos.mpr A)),by unfold coord half at *;linarith⟩
theorem jac_pos {w C t:ℝ} (W:Window w C) (ht:t∈Ioo 0 π):0<jac W t:=
  mul_pos (half_pos W) (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
theorem product_eq {w C:ℝ} (W:Window w C) (t:ℝ) :
    (coord W t-W.lo)*(W.hi-coord W t)=jac W t^2 := by
  have hu:W.hi=W.lo+2*half W:=by unfold half;ring
  unfold coord jac;conv_lhs=>arg 2;rw [hu]
  linear_combination -(half W)^2*(Real.sin_sq_add_cos_sq t)
theorem density {w C t:ℝ} (h:0<w) (W:Window w C) (ht:t∈Ioo 0 π) :
    paired J w C (coord W t)*jac W t=resolved W t := by
  let x:=coord W t;have i:=interior W ht
  have q:shape w x<C:=(W.inside x).mpr i
  have D:0<gauge w C W.lo W.hi x:=actual_positive W i
  have dx:0<jac W t:=jac_pos W ht
  have f:F w C x=(jac W t)^2*gauge w C W.lo W.hi x:=by
    change _= (jac W t)^2*(F w C x/((x-W.lo)*(W.hi-x)))
    rw [show (x-W.lo)*(W.hi-x)=jac W t^2 from product_eq W t]
    field_simp [dx.ne']
  have ht':height w C x=jac W t*sqrt (gauge w C W.lo W.hi x):=by
    change sqrt (F w C x)=_;rw [f,sqrt_mul (sq_nonneg _),sqrt_sq dx.le]
  change paired J w C x*jac W t=2*jNum w C x/sqrt (gauge w C W.lo W.hi x)
  rw [paired,(both_J h q).1,(both_J h q).2,ht'];field_simp [dx.ne',(sqrt_pos.mpr D).ne'];ring
theorem mean_rep {w C t:ℝ} (h:0<w) (W:Window w C) (ht:t∈Ioo 0 π):
    ∃ξ∈Ioo W.lo W.hi,resolved W t=sample w C (coord W t) ξ := by
  obtain ⟨ξ,I,Q⟩:=D4FluxM2TorusCollapseCurvature.at_radius h W (interior W ht)
  exact ⟨ξ,I,by rw [resolved,sample,Q]⟩
theorem integral {w C:ℝ} (h:0<w) (W:Window w C) :
    IntervalIntegrable (resolved W) volume 0 π ∧ (∫t:ℝ in 0..π,resolved W t)=charge W J := by
  have c:Continuous (coord W):=continuous_iff_continuousAt.mpr fun t=>(jet W t).continuousAt
  have n:∀t∈Ioo (min 0 π) (max 0 π),0≤jac W t:=fun t ht=>
    (jac_pos W (by simpa only [min_eq_left pi_pos.le,max_eq_right pi_pos.le] using ht)).le
  have tr:=intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g:=paired J w C) c.continuousOn
    (fun t _=>jet W t) n
  rw [(ends W).1,(ends W).2] at tr
  have jt:=tr.mpr (D4FluxM2TorusFiniteCharges.integrable_paired h W).1
  have rep:EqOn (fun x=>jac W x • ((paired J w C) ∘ coord W) x) (resolved W) (uIoo 0 π):=by
    intro t ht;rw [uIoo_of_le pi_pos.le] at ht
    change jac W t*paired J w C (coord W t)=resolved W t;rw [mul_comm];exact density h W ht
  refine ⟨jt.congr_uIoo rep,?_⟩
  rw [←intervalIntegral.integral_congr_uIoo rep,intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    c.continuousOn (fun t _=>jet W t) n,(ends W).1,(ends W).2];rfl
end AdS4CFT3.D4FluxM2TorusCosineChart
#print axioms AdS4CFT3.D4FluxM2TorusCosineChart.integral
