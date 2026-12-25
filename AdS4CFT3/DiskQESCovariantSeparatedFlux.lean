import AdS4CFT3.DiskQESCovariantSeparatedFG

/-!
# Off-diagonal null-cut Dirichlet-to-Neumann current

For a source separated in angle from the observation generator,
the actual variational radial current has an ordinary finite
boundary trace, three times the normalizable shape coefficient.
The proof bounds the differentiated kernel before integration.
No finite-part prescription for coincident shape derivatives is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel
open Covariant

theorem Separated.cube_bound {f : ℝ→ℝ} {φ t y : ℝ} (S : Separated f φ)
    (T : t∈Ioo (0:ℝ) 1) (Y : y∈Icc (-π) π) :
    |f y/denom t (φ-y)^3|≤S.mass/S.gap^3 := by
  by_cases h : f y=0
  · simp only [h,zero_div,abs_zero]; exact div_nonneg S.mass_nonneg (pow_nonneg S.gap_pos.le _)
  · rw [abs_div,abs_of_pos (pow_pos (denom_pos T _) 3)]
    have d:=pow_le_pow_left₀ S.gap_pos.le (S.denominator T Y h) 3
    exact (div_le_div_of_nonneg_right (S.bound y Y) (pow_nonneg (denom_pos T _).le _)).trans
      (div_le_div_of_nonneg_left S.mass_nonneg (pow_pos S.gap_pos _) d)

theorem Separated.flux_bound {f : ℝ→ℝ} {φ t y : ℝ} (S : Separated f φ)
    (T : t∈Ioo (0:ℝ) 1) (Y : y∈Icc (-π) π) :
    |radial t (φ-y)*f y|≤3*(S.mass/S.gap^2)+2*(S.mass/S.gap^3) := by
  let θ:=φ-y; let a:=lat t; let d:=denom t θ
  have A : 0<a := (lat_data T).1
  have a2 : a^2≤1 := by nlinarith only [(lat_data T).2.2,sq_nonneg t]
  have t2 : t^2≤1 := by nlinarith only [(lat_data T).2.2,sq_nonneg a]
  have u : |3*a^2|≤3 := by rw [abs_of_nonneg (by positivity)]; linarith only [a2]
  have v : |2*t^2*a*cos θ|≤2 := by
    rw [abs_mul,abs_of_nonneg (show 0≤2*t^2*a by positivity)]
    have j:=mul_le_of_le_one_right (sq_nonneg t) (lat_data T).2.1.le
    have c:=mul_le_of_le_one_right (show 0≤2*t^2*a by positivity) (abs_cos_le_one θ)
    nlinarith only [j,t2,c]
  have e : radial t θ*f y=(3*a^2)*responseDensity f φ t y-(2*t^2*a*cos θ)*(f y/d^3) := by
    unfold radial responseDensity d a θ; ring
  change |radial t θ*f y|≤_; rw [e]
  apply (abs_sub _ _).trans; rw [abs_mul (3*a^2) (responseDensity f φ t y),abs_mul (2*t^2*a*cos θ) (f y/d^3)]
  exact add_le_add (mul_le_mul u (S.density_bound T Y) (abs_nonneg _) (by norm_num))
    (mul_le_mul v (S.cube_bound T Y) (abs_nonneg _) (by norm_num))

theorem separated_current_limit {f : ℝ→ℝ} {φ : ℝ} (S : Separated f φ) :
    Tendsto (radialCurrent (extension f) φ) (𝓝[>] 0)
      (𝓝 (3*((∫y in -π..π,f y/(1-cos (φ-y))^2)/(2*π)))) := by
  let j:=fun t y=>radial t (φ-y)*f y
  have point (y:ℝ) (Y : y∈Icc (-π) π) : Tendsto (fun t=>j t y) (𝓝[>] 0) (𝓝 (j 0 y)) := by
    by_cases n : f y=0
    · simp only [j,n,mul_zero]; exact tendsto_const_nhds
    · have gp : 0<denom 0 (φ-y) := by rw [zero_denominator]; exact S.gap_pos.trans_le (S.away y Y n)
      have d : ContinuousAt (fun t=>denom t (φ-y)) 0 := continuousAt_const.sub (lat_cont.continuousAt.mul continuousAt_const)
      have l := lat_cont.continuousAt (x:=0)
      unfold j radial
      exact (((((l.pow 2).const_mul 3).div (d.pow 2) (pow_ne_zero 2 gp.ne')).sub
        (((((continuousAt_id.pow 2).const_mul 2).mul l).mul_const (cos (φ-y))).div (d.pow 3) (pow_ne_zero 3 gp.ne'))).mul_const (f y)).continuousWithinAt.tendsto
  have I : Tendsto (fun t=>∫y in -π..π,j t y) (𝓝[>] 0) (𝓝 (∫y in -π..π,j 0 y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*(S.mass/S.gap^2)+2*(S.mass/S.gap^3))
    · refine Eventually.of_forall fun t=>?_
      have m:=S.continuous.measurable
      have v : Measurable (j t) := by unfold j radial denom; fun_prop
      exact v.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
      apply ae_of_all _; intro y Y; rw [uIoc_of_le (show -π≤π by linarith only [pi_pos])] at Y
      rw [Real.norm_eq_abs]; exact S.flux_bound T ⟨Y.1.le,Y.2⟩
    · exact intervalIntegrable_const
    · apply ae_of_all _; intro y Y; rw [uIoc_of_le (show -π≤π by linarith only [pi_pos])] at Y
      exact point y ⟨Y.1.le,Y.2⟩
  have val (y:ℝ) : j 0 y=3*(f y/(1-cos (φ-y))^2) := by
    simp only [j,radial,lat_at_rim,zero_denominator,one_pow,mul_one,zero_pow (by decide: (2:ℕ)≠0),mul_zero,zero_mul,zero_div,sub_zero]; ring
  have V:=I.div_const (2*π)
  simp_rw [val] at V; rw [intervalIntegral.integral_const_mul,mul_div_assoc] at V
  apply V.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T using (extension_currents S.continuous T φ).1.symm

#print axioms separated_current_limit
end AdS4CFT3.DiskQES.ConeKernel
