import AdS4CFT3.AnnularRTThinLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The annular near-contact coefficient is the vacuum strip coefficient

The limiting width and action integrals, which look different after the
waist rescaling, differ by an explicit exact derivative with zero values
at both ends. Substitution t=sin(s) gives the identical definite integral
of t²/√(1−t⁴) used for the AdS₄ planar strip. This step concerns the
regular connected family; picking the minimizer requires a separate
scale-selection argument.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def stripContactFlux (s : ℝ) := sin s*cos s/(1+sqrt (1+sin s^2))
def stripReferenceIntegral := ∫t in Ioo (0:ℝ) 1,t^2/sqrt (1-t^4)

theorem contact_flux_d (s : ℝ) : HasDerivAt stripContactFlux (stripAreaMode s-stripWidthMode s) s := by
  let x := sin s
  let y := cos s
  let B := sqrt (1+x^2)
  have b : 0<1+x^2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have bp : 0<B := sqrt_pos.mpr b
  have sum : 0<1+B := by linarith
  have bs : B^2=1+x^2 := sq_sqrt b.le
  have tr : x^2+y^2=1 := sin_sq_add_cos_sq s
  have Q := ((((hasDerivAt_sin s).fun_pow 2).const_add 1).sqrt b.ne').const_add 1
  apply (((hasDerivAt_sin s).fun_mul (hasDerivAt_cos s)).fun_div Q sum.ne').congr_deriv
  change ((y*y+x*(-x))*(1+B)-x*y*((2*x^(2-1)*y)/(2*B)))/(1+B)^2=1/(B*(1+B))-x^2/B
  norm_num only [Nat.reduceSub,pow_one]
  field_simp [bp.ne',sum.ne']
  linear_combination (norm:=ring_nf) (B+1)*tr+y^2*bs

theorem contact_modes_integrate_equally : (∫s in 0..π/2,stripAreaMode s)=angularStripWidth := by
  have h (s : ℝ) : 0<1+sin s^2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have B : Continuous (fun s:ℝ=>sqrt (1+sin s^2)) := (continuous_const.add (continuous_sin.pow 2)).sqrt
  have C : Continuous stripWidthMode := (continuous_sin.pow 2).div B (fun s=>(sqrt_pos.mpr (h s)).ne')
  have F : Continuous stripAreaMode := continuous_const.div (B.mul (continuous_const.add B))
    (fun s=>(mul_pos (sqrt_pos.mpr (h s)) (add_pos zero_lt_one (sqrt_pos.mpr (h s)))).ne')
  have U := F.intervalIntegrable 0 (π/2) (μ:=volume)
  have V := C.intervalIntegrable 0 (π/2) (μ:=volume)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>contact_flux_d s) (U.sub V)
  rw [intervalIntegral.integral_sub U V] at E
  simp only [stripContactFlux,cos_pi_div_two,sin_zero,mul_zero,zero_mul,zero_div,sub_zero] at E
  unfold angularStripWidth; linarith

theorem strip_constant_is_planar_integral : angularStripWidth=stripReferenceIntegral := by
  let g := fun t:ℝ=>t^2/sqrt (1-t^4)
  have o : (0:ℝ)≤π/2 := by positivity
  have J := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=π/2) (g:=g) (f:=sin) (f':=cos)
    continuous_sin.continuousOn (fun s _=>hasDerivAt_sin s)
    (fun s S=>by rw [min_eq_left o,max_eq_right o] at S; exact cos_nonneg_of_mem_Icc ⟨by linarith only [S.1,pi_pos],S.2.le⟩)
  rw [sin_zero,sin_pi_div_two,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at J
  rw [←show (∫t in Ioo (0:ℝ) 1,g t)=stripReferenceIntegral from rfl,←J]
  unfold angularStripWidth
  simp only [intervalIntegral.integral_of_le o,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo; intro s S
  have cp := cos_pos_of_mem_Ioo ⟨by linarith only [S.1,pi_pos],S.2⟩
  have id : 1-sin s^4=cos s^2*(1+sin s^2) := by
    linear_combination (norm:=ring_nf) -(1+sin s^2)*(sin_sq_add_cos_sq s)
  change sin s^2/sqrt (1+sin s^2)=sin s^2/sqrt (1-sin s^4)*cos s
  rw [id,sqrt_mul (sq_nonneg _),sqrt_sq cp.le]; field_simp [cp.ne']

theorem width_action_product_shallow :
    Tendsto (fun a=>halfWidth a*finiteHalfArea a) (𝓝[>] (0:ℝ)) (𝓝 (-(stripReferenceIntegral^2))) := by
  have H := shallow_width_limit.mul shallow_action_limit
  rw [contact_modes_integrate_equally,strip_constant_is_planar_integral,show stripReferenceIntegral*(-stripReferenceIntegral)= -(stripReferenceIntegral^2) by ring] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a A
  field_simp [(show 0<a from A).ne']

#print axioms contact_modes_integrate_equally
#print axioms strip_constant_is_planar_integral
end AdS4CFT3.AnnularRT
