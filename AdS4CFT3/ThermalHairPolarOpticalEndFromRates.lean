import AdS4CFT3.ThermalHairPolarGeometricSchurRegion
import AdS4CFT3.ThermalHairPolarFluxHorizonGeometry
import AdS4CFT3.ThermalHairPolarMellinBackreaction
import AdS4CFT3.ThermalHairPolarSpectralMomentumLimit

/-!
# No independent optical infinity datum for a regular finite-hair background

The symplectic optical balance needs (r²Z/2−rS)/r→1. The leading
limits Z/r→2 and S/r²→1 separately do not control that cancellation.
Instead differentiate the enthalpy: its derivative is the true lapse,
which tends to one. A radial mean-value estimate gives the required
quotient. The same genuine scalar flux primitive determines the
horizon KG relation k p₀=D₀ V′(φ₀); neither optical endpoint now
needs to be separately supplied as a perturbation hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency ConstraintLift
open scoped Topology

theorem sublinear_from_vanishing_derivative {R : ℝ} {f v : ℝ→ℝ} (j : ∀r,R<r → HasDerivAt f (v r) r)
    (lim : Tendsto v atTop (𝓝 0)) : Tendsto (fun r=>f r/r) atTop (𝓝 0) :=by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have b:=lim.norm.eventually (Iio_mem_nhds (show ‖(0:ℝ)‖<ε/2 by simpa using half_pos ep))
  obtain ⟨u,ub⟩:=eventually_atTop.mp b
  let a:=max 1 (max u (R+1))
  have ap:0<a:=zero_lt_one.trans_le (le_max_left ..)
  have au:u≤a:=(le_max_left ..).trans (le_max_right ..)
  have ra:R<a:=lt_of_lt_of_le (lt_add_one R) ((le_max_right ..).trans (le_max_right ..))
  have tail:Tendsto (fun r : ℝ=>‖f a‖/r) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ‖f a‖
  filter_upwards [eventually_ge_atTop a,tail.eventually (Iio_mem_nhds (half_pos ep))] with r ar h
  have rp:=ap.trans_le ar
  have v':∀x∈Icc a r,HasDerivWithinAt f (v x) (Icc a r) x:=fun x hx=>(j x (ra.trans_le hx.1)).hasDerivWithinAt
  have bd:∀x∈Ico a r,‖v x‖≤ε/2:=fun x hx=>(ub x (au.trans hx.1)).le
  have e:=norm_image_sub_le_of_norm_deriv_le_segment' v' bd r ⟨ar,le_rfl⟩
  have tri:‖f r‖≤‖f r-f a‖+‖f a‖:=by simpa only [sub_add_cancel] using norm_add_le (f r-f a) (f a)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos rp];apply (div_lt_iff₀ rp).mpr
  have fd:‖f a‖<ε/2*r:=(div_lt_iff₀ rp).mp h
  simp only [Real.norm_eq_abs] at e tri fd
  nlinarith [mul_nonneg (half_pos ep).le ap.le]

theorem true_optical_infinity {R : ℝ} {d s Z φ p b : ℝ→ℝ} (F : GeometricRates d s Z φ p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField b)) :
    MetricInfinity (reField d) (reField s) (reField Z) (reField p) :=by
  have de:Tendsto (fun r=>d r-1) atTop (𝓝 0):=remove_radius F.lapse
  have se:Tendsto (fun r : ℝ=>s r/r^2-1) atTop (𝓝 0):=remove_radius F.speed
  have dl:Tendsto d atTop (𝓝 1):=by simpa using de.add_const 1
  have sl:Tendsto (fun r : ℝ=>s r/r^2) atTop (𝓝 1):=by simpa using se.add_const 1
  let e:=enthalpy Z s
  have j(r : ℝ)(er : R<r):HasDerivAt (fun t=>e t-t) (d r-1) r:=(enthalpy_jet B er).fun_sub (hasDerivAt_id' r)
  have q:=(sublinear_from_vanishing_derivative j de).add_const 1
  have lim:Tendsto (fun r=>e r/r) atTop (𝓝 1):=by
    apply (show Tendsto (fun r=>(e r-r)/r+1) atTop (𝓝 1) from by simpa using q).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [n] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · simpa [reField] using lift_rate sl
  · change Tendsto (fun r : ℝ=>(d r:ℂ)) atTop (𝓝 1)
    simpa only [Complex.ofReal_one] using lift_rate dl
  · simpa [reField,pow_two,mul_assoc] using lift_rate F.slope
  · simpa [e,enthalpy,reField] using lift_rate lim

theorem simple_thermal_limits {R k d₀ p₀ p₁ l B₀ U₀ γ : ℝ} {d s Z p b M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p b M) (D : ArealDensity R γ d s Z p) :
    Tendsto s (𝓝[>]R) (𝓝 0) ∧ Tendsto Z (𝓝[>]R) (𝓝 k) :=by
  have rad:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have u:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by simpa only [sub_self] using rad.sub_const R
  have h₀:Tendsto s (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>s r/(r-R)*(r-R)) (𝓝[>]R) (𝓝 0) from by simpa only [mul_zero] using H.speedRatio.mul u).congr'
    filter_upwards [self_mem_nhdsWithin] with r (er : R<r) using div_mul_cancel₀ _ (sub_ne_zero.mpr er.ne')
  refine ⟨h₀,?_⟩
  apply (show Tendsto (fun r=>deriv s r+s r*(deriv d r/d r)) (𝓝[>]R) (𝓝 k) from by simpa only [zero_mul,add_zero] using H.normalSpeed.add (h₀.mul H.density)).congr'
  filter_upwards [self_mem_nhdsWithin] with r h using (D.redshift r h).symm

theorem true_optical_horizon {R k d₀ p₀ p₁ l B₀ U₀ γ : ℝ} {d s Z p b M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p b M) (D : ArealDensity R γ d s Z p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField b)) :
    HorizonGeometry R (reField d) (reField s) (reField Z) (reField p) (reField b) d₀ k p₀ B₀ :=by
  obtain ⟨s₀,z₀⟩:=simple_thermal_limits H D
  apply get_horizon_geometry H.radius H.gravity H.speed D.speedJet _ s₀ H.normalSpeed z₀ H.lapseTip H.scalarTip H.potentialTip
  intro r er
  have j:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.scalar r er)
  convert j using 1 <;> first | (funext t;dsimp [reField];norm_num [Complex.mul_re,Complex.mul_im,pow_two]) |
    (dsimp [reField];norm_num [Complex.mul_re,Complex.mul_im,pow_two])

theorem actual_log_scale {μ : ℝ} (mp : 0<μ) :
    Scale (reField (fun r=>Real.log (r/μ))) (reField (fun r=>r^(3/2:ℝ))) :=by
  apply scale_of_real
  · exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  · intro r rp
    rw [←Real.rpow_natCast (r^(3/2:ℝ)) 2,←Real.rpow_mul rp.le];norm_num

#print axioms true_optical_infinity
#print axioms true_optical_horizon
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
