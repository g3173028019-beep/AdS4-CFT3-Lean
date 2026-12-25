import AdS4CFT3.ThermalHairPolarDynamicHorizonStaticCenter

/-!
# True horizon geometry fixes positive redshift and the projected constraint gap

Derive the Einstein enthalpy derivative from the actual
background derivative rows rather than assume a separate
global chart. True nonextremal horizon limits give
E(R+)=R²k/2>0, and positive lapse makes E monotone.
Hence the redshift and the positive-λ exterior Schur
combination are strictly positive everywhere. This
supplies the geometric inputs of the direct whole-ray
static continuation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency UVScale
open scoped Topology

theorem real_enthalpy_jet_from_constraint {R γ:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun t:ℝ=>t^2*Z t/2-t*s t) (d r) r:=by
  have S:HasDerivAt s (Z r-γ*r*(p r)^2*s r) r:=by
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)
  have Zj:HasDerivAt Z (2*(d r+s r)/r^2-2*γ*(p r)^2*s r) r:=by
    simpa [realLift,redshiftJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.redshift r hr)
  have I:=hasDerivAt_id r
  have rn:r≠0:=(G.radius.trans hr).ne'
  apply ((((I.fun_pow 2).fun_mul Zj).div_const 2).fun_sub (I.fun_mul S)).congr_deriv
  simp only [id_eq]
  field_simp [rn] <;> ring

theorem actual_horizon_real_speed_redshift_limits {R k d₀ p₀ p₁ l₀ B₀ U₀ γ:ℝ}
    {d s Z p b M:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ):
    Tendsto s (𝓝[>]R) (𝓝 0)∧Tendsto Z (𝓝[>]R) (𝓝 k):=by
  have r0:Tendsto (fun r:ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by
    have C:Continuous (fun r:ℝ=>r-R):=continuous_id.sub continuous_const
    simpa only [sub_self] using (C.tendsto R).mono_left nhdsWithin_le_nhds
  have speed:Tendsto s (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>s r/(r-R)*(r-R)) (𝓝[>]R) (𝓝 0) by
      simpa only [mul_zero] using T.speedRatio.mul r0).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (show R<r from hr).ne')
  have red:Tendsto Z (𝓝[>]R) (𝓝 k):=by
    apply (show Tendsto (fun r=>deriv s r+s r*(deriv d r/d r)) (𝓝[>]R) (𝓝 k) by
      simpa only [zero_mul,add_zero] using T.normalSpeed.add (speed.mul T.density)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (real_redshift_from_constraint_geometry G hr (T.lapse r hr).ne').symm
  exact ⟨speed,red⟩

theorem true_exterior_enthalpy_redshift_positive {R k d₀ p₀ p₁ l₀ B₀ U₀ γ:ℝ}
    {d s Z p b M:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ):
    (∀r>R,R^2*k/2≤r^2*Z r/2-r*s r)∧
    (∀r>R,0<Z r)∧
    (∀l>0,∀r>R,0<r*Z r-2*s r+l*d r):=by
  obtain ⟨s0,Z0⟩:=actual_horizon_real_speed_redshift_limits T G
  let E:=fun r:ℝ=>r^2*Z r/2-r*s r
  have r0:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have E0:Tendsto E (𝓝[>]R) (𝓝 (R^2*k/2)):=by
    simpa [E] using (((r0.pow 2).mul Z0).div_const 2).sub (r0.mul s0)
  have J(r:ℝ)(hr:R<r):HasDerivAt E (d r) r:=real_enthalpy_jet_from_constraint G hr
  have mono:MonotoneOn E (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(J r h).deriv];exact (T.lapse r h).le
  have lower(r:ℝ)(hr:R<r):R^2*k/2≤E r:=by
    apply le_of_tendsto E0
    filter_upwards [Ioo_mem_nhdsGT hr] with t h
    exact mono h.1 hr h.2.le
  have tippos:0<R^2*k/2:=div_pos (mul_pos (pow_pos T.radius _) T.gravity) (by norm_num)
  refine ⟨lower,?_ ,?_⟩
  · intro r hr
    have hp:=tippos.trans_le (lower r hr)
    have rsp:0<r*s r:=mul_pos (T.radius.trans hr) (T.speed r hr)
    have x:0<r^2*Z r/2:=by dsimp [E] at hp;linarith
    by_contra! hn
    have bad:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hn
    linarith
  · intro l lp r hr
    have rp:=T.radius.trans hr
    have ep:=tippos.trans_le (lower r hr)
    have Eq:r*Z r-2*s r+l*d r=2*E r/r+l*d r:=by dsimp [E];field_simp [rp.ne'] <;> ring
    rw [Eq]
    exact add_pos (div_pos (mul_pos (by norm_num) ep) rp) (mul_pos lp (T.lapse r hr))

#print axioms true_exterior_enthalpy_redshift_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
