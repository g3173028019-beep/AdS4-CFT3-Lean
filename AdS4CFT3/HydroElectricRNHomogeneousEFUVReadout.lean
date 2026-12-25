import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalIndependent
/-!
# Homogeneous actual RN UV normal coefficients and Ward contact

The regular EF gauge optical solution has a metric normal
coefficient fixed by the electric source, not by an independent
unknown metric integration constant. Its leading cubic value
is 4L(0)/3. The physical scaled Maxwell displacement at the UV
is L'(0)−sL(0)−aB(0); both the optical rephase and the metric
charge contact term are retained.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

lemma vectorB_continuous {L:ℝ→ℂ} (B0:ℂ) (C:ContinuousOn L (Icc 0 1)):
    ContinuousOn (vectorB L B0) (Icc 0 1):=by
  let F:=fun x:ℝ=>L (projIcc 0 1 (by norm_num) x)
  have FC:Continuous F:=C.restrict.comp continuous_projIcc
  have C':Continuous (vectorB F B0):=by
    unfold vectorB
    apply Continuous.const_add
    apply intervalIntegral.continuous_primitive
    intro x y
    exact (((Complex.continuous_ofReal.pow 2).const_mul 4).mul FC).intervalIntegrable x y
  apply C'.continuousOn.congr
  intro u U
  unfold vectorB
  congr 1
  apply intervalIntegral.integral_congr
  intro x X
  rw [uIcc_of_le U.1] at X
  simp [F,projIcc_of_mem (by norm_num: (0:ℝ)≤1) ⟨X.1,X.2.trans U.2⟩]

theorem vector_current_uv {a:ℝ} {s:ℂ} {L Ld:ℝ→ℂ}
    (A:RegularEF a 0 0 s L Ld) (B0:ℂ):
    Tendsto (fun u=>vectorDensity a s L Ld B0 u 1 2) (𝓝[>](0:ℝ))
      (𝓝 (Ld 0-s*L 0-(a:ℂ)*B0)):=by
  have B:=end_left (vectorB_continuous B0 A.fieldC)
  rw [vectorB_uv] at B
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have C:=((B.const_mul (-(a:ℂ))).sub ((end_left A.fieldC).const_mul s)).add
    (F.mul (end_left A.slopeC))
  have E:∀u:ℝ,vectorDensity a s L Ld B0 u 1 2=
        -(a:ℂ)*vectorB L B0 u-s*L u+(f a u:ℂ)*Ld u:=by
    intro u;rw [vector_density_eq];simp [efDensityMatrix]
  simp_rw [E]
  convert C using 1 <;>ring

lemma cubic_integral (u:ℝ):
    (∫x in (0:ℝ)..u,4*(x:ℂ)^2)=4/3*(u:ℂ)^3:=by
  have D:∀x:ℝ,HasDerivAt (fun t:ℝ=>4/3*(t:ℂ)^3) (4*(x:ℂ)^2) x:=by
    intro x
    have h:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
    apply ((h.pow 3).const_mul (4/3:ℂ)).congr_deriv
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x)
    (((Complex.continuous_ofReal.pow 2).const_mul 4).intervalIntegrable 0 u)]
  norm_num

lemma real_cubic_integral (u:ℝ) (ε:ℝ):
    (∫x in (0:ℝ)..u,4*ε*x^2)=4*ε/3*u^3:=by
  have D:∀x:ℝ,HasDerivAt (fun t:ℝ=>4*ε/3*t^3) (4*ε*x^2) x:=by
    intro x
    apply (((hasDerivAt_id' x).pow 3).const_mul (4*ε/3)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x)
    (((continuous_id.pow 2).const_mul (4*ε)).intervalIntegrable 0 u)]
  ring

/-- Actual cubic normal coefficient of the homogeneous metric
field, obtained by a weighted integral estimate of the true
electric profile near the boundary, not a formal Taylor jet. -/
theorem vector_metric_normal {L:ℝ→ℂ} (B0:ℂ) (C:ContinuousOn L (Icc 0 1)):
    Tendsto (fun u:ℝ=>(vectorB L B0 u-B0)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (4/3*L 0)):=by
  apply Metric.tendsto_nhds.2
  intro ε ep
  have T:=end_left C
  have E:∀ᶠ x in 𝓝[>](0:ℝ),‖L x-L 0‖<3*ε/8:=by
    have h:∀ᶠ x in 𝓝[>](0:ℝ),dist (L x) (L 0)<3*ε/8:=
      (Metric.tendsto_nhds.mp T) _ (by positivity)
    simpa only [dist_eq_norm] using h
  obtain ⟨δ,δ0,P⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  filter_upwards [Ioo_mem_nhdsGT (lt_min δ0 (by norm_num:0<(1:ℝ)))] with u U
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have I:u≤1:=(U.2.trans_le (min_le_right _ _)).le
  have K:ContinuousOn (fun x:ℝ=>4*(x:ℂ)^2*(L x-L 0)) (Icc 0 1):=
    ((Complex.continuous_ofReal.continuousOn.pow 2).const_mul 4).mul (C.sub continuousOn_const)
  have B:‖∫x in (0:ℝ)..u,4*(x:ℂ)^2*(L x-L 0)‖≤4*(3*ε/8)/3*u^3:=by
    have G:Continuous (fun x:ℝ=>4*(3*ε/8)*x^2):=by fun_prop
    have E:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume)
      (f:=fun x:ℝ=>4*(x:ℂ)^2*(L x-L 0)) U.1.le
      (ae_of_all _ (fun x X=>by
        have X':x∈Ioo (0:ℝ) δ:=⟨X.1,X.2.trans_lt (U.2.trans_le (min_le_left _ _))⟩
        have p:‖L x-L 0‖<3*ε/8:=P X'
        simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos X.1,
          show ‖(4:ℂ)‖=4 by norm_num]
        exact (mul_le_mul_of_nonneg_left p.le (show 0≤(4:ℝ)*x^2 by positivity)).trans_eq (by ring)))
      (G.intervalIntegrable 0 u)
    rw [real_cubic_integral] at E
    exact E
  have e:(vectorB L B0 u-B0)/(u:ℂ)^3-4/3*L 0=
      (∫x in (0:ℝ)..u,4*(x:ℂ)^2*(L x-L 0))/(u:ℂ)^3:=by
    unfold vectorB
    rw [add_sub_cancel_left]
    have h₁:IntervalIntegrable (fun x:ℝ=>4*(x:ℂ)^2*L x) volume 0 u:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le U.1.le]
      exact (((Complex.continuous_ofReal.continuousOn.pow 2).const_mul 4).mul C).mono (Icc_subset_Icc_right I)
    have h₂:IntervalIntegrable (fun x:ℝ=>4*(x:ℂ)^2*L 0) volume 0 u:=
      (((Complex.continuous_ofReal.pow 2).const_mul 4).mul continuous_const).intervalIntegrable 0 u
    have Q:(∫x in (0:ℝ)..u,4*(x:ℂ)^2*(L x-L 0))=
        (∫x in (0:ℝ)..u,4*(x:ℂ)^2*L x)-(∫x in (0:ℝ)..u,4*(x:ℂ)^2)*L 0:=by
      rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub h₁ h₂]
      apply intervalIntegral.integral_congr
      intro x X
      ring
    rw [Q,cubic_integral]
    field_simp [u0] <;> ring
  rw [dist_eq_norm,e,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.1]
  apply (div_lt_iff₀ (pow_pos U.1 3)).mpr
  exact B.trans_lt (by nlinarith [mul_pos ep (pow_pos U.1 3)])

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
