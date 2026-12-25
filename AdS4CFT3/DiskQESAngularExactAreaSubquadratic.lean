import AdS4CFT3.DiskQESAngularWeakEnergyArea

/-!
# The exact physical area is subquadratic at large amplitude
The rationalized exact nonpolynomial area has pointwise
large-amplitude slope growth linear rather than quadratic.
For any actual complete physical gradient vector, the
normalized finite area along its large real scale tends
to zero, by domination by its genuine integrable Jacobi
quadratic density. This establishes a precise obstruction
to any assertion of global H¹ quadratic coercivity of
the exact area. It also distinguishes a stationary QES
under a negative supplied state curvature from global
entropy minimization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_damped_large_amplitude_zero {t u : ℝ} (T : 0<t) (U : 0≤u):
    Tendsto (fun c:ℝ=>damped c t u) atTop (𝓝 0) := by
  by_cases E:u=0
  · subst u
    simp only [damped,mul_zero,zero_div,tendsto_const_nhds]
  · have U0:0<u:=lt_of_le_of_ne U (Ne.symm E)
    have P:Tendsto (fun c:ℝ=>c^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
    have Q:Tendsto (fun c:ℝ=>1+2*c^2*t^2*u) atTop atTop:=by
      have H:=P.const_mul_atTop (show 0<2*t^2*u by positivity)
      have L:=H.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
      apply L.congr
      intro c
      ring
    have L:Tendsto (fun c:ℝ=>1+sqrt (1+2*c^2*t^2*u)) atTop atTop:=by
      have H:=tendsto_sqrt_atTop.comp Q
      exact H.atTop_add (tendsto_const_nhds (x:=(1:ℝ))) |>.congr (fun c=>by simp only [Function.comp_apply,add_comm])
    exact tendsto_const_nhds.div_atTop L

theorem actual_weak_large_scale_area_rationalized (u : DiskEnergyHilbert) (c : ℝ):
    weakPhysicalAreaDefect (c • u)=c^2*(∫x,damped c x.1 (weakJacobiDensity u x) ∂diskMeasure) := by
  unfold weakPhysicalAreaDefect
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (u 0),Lp.coeFn_smul c (u 1)] with x A B
  unfold weakPhysicalAreaDensity weakJacobiDensity damped
  change 2*((((c • u 0:DiskGradientL2) x)^2+((c • u 1:DiskGradientL2) x)^2)/2)/
    (1+sqrt (1+2*1^2*x.1^2*((((c • u 0:DiskGradientL2) x)^2+((c • u 1:DiskGradientL2) x)^2)/2)))=_
  rw [A,B,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have E:((c*u 0 x)^2+(c*u 1 x)^2)/2=c^2*((u 0 x)^2+(u 1 x)^2)/2:=by ring
  rw [E]
  have Q:1+2*(1:ℝ)^2*x.1^2*(c^2*((u 0 x)^2+(u 1 x)^2)/2)=
      1+2*c^2*x.1^2*(((u 0 x)^2+(u 1 x)^2)/2):=by ring
  rw [Q]
  ring

theorem actual_weak_large_scale_area_subquadratic (u : DiskEnergyHilbert):
    Tendsto (fun c:ℝ=>weakPhysicalAreaDefect (c • u)/c^2) atTop (𝓝 0) := by
  let J:=weakJacobiDensity u
  have I:=weak_jacobi_density_integrable u
  have L:Tendsto (fun c:ℝ=>∫x,damped c x.1 (J x) ∂diskMeasure) atTop (𝓝 (∫_:ℝ×ℝ,(0:ℝ) ∂diskMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=fun c x=>damped c x.1 (J x)) J
    · exact Eventually.of_forall fun c=>((damped_cont c).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk I.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · exact Eventually.of_forall fun c=>ae_of_all _ fun x=>by
        obtain ⟨A,B⟩:=damping_bounds (weak_jacobi_density_nonneg u x) c x.1
        rw [Real.norm_eq_abs,abs_of_nonneg A]
        exact B
    · exact I
    · filter_upwards [ae_actual_depth] with x X
      exact actual_damped_large_amplitude_zero X.1 (weak_jacobi_density_nonneg u x)
  rw [integral_zero] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with c C
  rw [actual_weak_large_scale_area_rationalized]
  field_simp [(show 0<c by linarith only [C]).ne']
  rfl

theorem exact_weak_area_not_uniform_quadratic_coercive (u : DiskEnergyHilbert) (U : u≠0):
    ¬∃C:ℝ,0<C ∧ ∀v:DiskEnergyHilbert,C*‖v‖^2≤weakPhysicalAreaDefect v := by
  rintro ⟨C,C0,H⟩
  have N:0<‖u‖:=norm_pos_iff.mpr U
  have L:=actual_weak_large_scale_area_subquadratic u
  have K:∀ᶠc:ℝ in atTop,C*‖u‖^2≤weakPhysicalAreaDefect (c • u)/c^2:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with c E
    have P:0<c:=by linarith only [E]
    apply (le_div_iff₀ (sq_pos_of_pos P)).mpr
    have Z:=H (c • u)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos P,mul_pow] at Z
    nlinarith only [Z]
  have V:=le_of_tendsto_of_tendsto tendsto_const_nhds L K
  exact (not_le.mpr (mul_pos C0 (sq_pos_of_pos N))) V

#print axioms actual_weak_large_scale_area_subquadratic
#print axioms exact_weak_area_not_uniform_quadratic_coercive
end AdS4CFT3.DiskQES.Angular
