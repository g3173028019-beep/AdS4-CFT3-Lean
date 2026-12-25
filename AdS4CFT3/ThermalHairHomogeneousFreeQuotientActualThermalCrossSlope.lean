import AdS4CFT3.ThermalHairHomogeneousActualFixedEntropyCubicCurvature
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientPositiveSourceMinor

/-! # True thermal-scalar cross derivative at fixed horizon area

The measured physical Hawking gravity K=2+a²Q gives, along
the exact fixed-radius curve c(t)=a²c/t²,
  dT/da = 2a[Q+a²Q_s−cQ_c]/(4π).
Since the physical BF amplitude derivative is R√R, the
canonical H_{Sα}=∂T/∂α at fixed entropy is their ratio.
This identifies the actual thermal-scalar cross stiffness
and not just the thermodynamic determinant. In the bald
limit Q(0,c)=2c+τ₀, the rescaled cross coefficient tends
to τ₀/(2π), exactly the original gravitational temperature
overlap. Actual reciprocity equates the opposite cross entry.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientFixedRadiusTemperature (Q:(ℝ×ℝ)→ℝ) (a c t:ℝ):ℝ:=
  (2+t^2*Q (freeQuotientFixedRadiusControl a c t))/(4*Real.pi)

theorem free_quotient_fixed_radius_temperature_derivative
    {Q:(ℝ×ℝ)→ℝ} {a c:ℝ} (an:a≠0) (D:DifferentiableAt ℝ Q (a^2,c)):
    HasDerivAt (freeQuotientFixedRadiusTemperature Q a c)
      (2*a*freeQuotientFixedEntropyCurvatureCoeff Q a c/(4*Real.pi)) a:=
  (free_quotient_fixed_radius_source_ratio_derivative (P:=Q) (χref:=2) an D).div_const _

theorem actual_fixed_radius_curve_temperature_slope
    {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M p u x sα)
    (fix:U.tangent.2=0) {A T:ℝ}
    (AD:HasDerivAt (fun s=>(U.state s).2) A U.t)
    (TD:HasDerivAt (fun s=>(U.source s).1) T U.t)
    (an:A≠0):
    M.αa≠0∧M.hSα=T/A:=by
  have a0:HasDerivAt (fun s=>(U.state s).2) ((M.horizonStateJacobian p u U.tangent).2) U.t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.state_jet
  have t0:HasDerivAt (fun s=>(U.source s).1) ((M.horizonSourceJacobian p u U.tangent).1) U.t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.source_jet
  have ae:=a0.unique AD
  have te:=t0.unique TD
  rw [M.horizon_state_jacobian_apply] at ae
  rw [M.horizon_source_jacobian_apply] at te
  simp [RealStaticStateResponse.alpha,RealStaticStateResponse.temp,fix] at ae te
  have αne:M.αa≠0:=fun z=>an (by rw [z,zero_mul] at ae;exact ae.symm)
  have tn:U.tangent.1≠0:=fun z=>an (by rw [z,mul_zero] at ae;exact ae.symm)
  refine ⟨αne,?_⟩
  unfold RealStaticStateResponse.hSα
  rw [←ae,←te]
  field_simp [αne,tn]

theorem actual_fixed_radius_free_quotient_temperature_cross_stiffness
    {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M p u x sα)
    {Q:(ℝ×ℝ)→ℝ} {R a c:ℝ} (Rp:0<R) (an:a≠0)
    (D:DifferentiableAt ℝ Q (a^2,c)) (ut:U.t=a) (fix:U.tangent.2=0)
    (αread:∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s)
    (Tread:∀ᶠ s in 𝓝 U.t,(U.source s).1=freeQuotientFixedRadiusTemperature Q a c s):
    M.αa≠0∧M.hSα=a*freeQuotientFixedEntropyCurvatureCoeff Q a c/(2*Real.pi*R*Real.sqrt R):=by
  have w:0<R*Real.sqrt R:=mul_pos Rp (Real.sqrt_pos.mpr Rp)
  have da0:HasDerivAt (fun s:ℝ=>R*Real.sqrt R*s) (R*Real.sqrt R) U.t:=by
    simpa using (hasDerivAt_id' U.t).const_mul (R*Real.sqrt R)
  have da:=da0.congr_of_eventuallyEq αread
  have dt0:=free_quotient_fixed_radius_temperature_derivative an D
  rw [←ut] at dt0
  have Tread0:∀ᶠ s in 𝓝 U.t,(U.source s).1=freeQuotientFixedRadiusTemperature Q U.t c s:=by simpa only [ut] using Tread
  obtain ⟨n,e⟩:=actual_fixed_radius_curve_temperature_slope U fix da (dt0.congr_of_eventuallyEq Tread0) w.ne'
  refine ⟨n,?_⟩
  rw [e,ut]
  field_simp [Real.pi_ne_zero,Rp.ne',(Real.sqrt_pos.mpr Rp).ne'] <;> ring

theorem free_quotient_fixed_radius_thermal_coeff_limit
    {Q:(ℝ×ℝ)→ℝ} {c₀ τ₀:ℝ}
    (D:ContDiffAt ℝ 1 Q (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+τ₀):
    Tendsto (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2) (𝓝 (0,c₀)) (𝓝 τ₀):=by
  have cJet:HasDerivAt (fun c:ℝ=>((0:ℝ),c)) ((0:ℝ),1) c₀:=(hasDerivAt_const c₀ 0).prodMk (hasDerivAt_id' c₀)
  have C:=((D.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c₀ cJet)
  have T:HasDerivAt (fun c:ℝ=>2*c+τ₀) 2 c₀:=by simpa using ((hasDerivAt_id' c₀).const_mul 2).add_const τ₀
  have dc:=C.unique (T.congr_of_eventuallyEq base)
  let X:=fun z:ℝ×ℝ=>(z.1^2,z.2)
  have X0:X (0,c₀)=(0,c₀):=by simp [X]
  have Xc:ContinuousAt X (0,c₀):=by unfold X;fun_prop
  have qc:ContinuousAt Q (X (0,c₀)):=by rw [X0];exact D.continuousAt
  have CQ:ContinuousAt (Q ∘ X) (0,c₀):=qc.comp Xc
  have jC:ContinuousAt (fderiv ℝ Q) (X (0,c₀)):=by rw [X0];exact D.continuousAt_fderiv (by norm_num)
  have JC:=jC.comp Xc
  have aC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ Q (X z) (1,0)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp JC
  have cC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ Q (X z) (0,1)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp JC
  have H:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2) (0,c₀):=by
    change ContinuousAt (fun z:ℝ×ℝ=>(Q ∘ X) z+z.1^2*fderiv ℝ Q (X z) (1,0)-z.2*fderiv ℝ Q (X z) (0,1)) _
    fun_prop
  have Z:freeQuotientFixedEntropyCurvatureCoeff Q 0 c₀=τ₀:=by
    simp [freeQuotientFixedEntropyCurvatureCoeff,base.self_of_nhds,dc]
    ring
  simpa only [Z] using H.tendsto

#print axioms actual_fixed_radius_free_quotient_temperature_cross_stiffness
#print axioms free_quotient_fixed_radius_thermal_coeff_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
