import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualHessian

/-! # Exact near-bald scaling of the physical thermodynamic determinant

The actual area/α chart has raw derivative determinant
−vol R⁵√R a²/(4G), whereas the exact source determinant at
κ=χ is −2a⁴R√R/(4π) Z. Their ratio with scalar work N is
  det H = 2GN a² Z/(π vol R⁴).
For the Einstein normalization N=γvol/(4πG), it is
γ a² Z/(2π² R⁴), hence det H/a² converges to γ B_can/π².
This identifies the true soft critical thermal eigenvalue scale
without a truncated effective-potential Hessian.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem free_quotient_extensive_state_raw_det_exact
    {vol G a c:ℝ} (pos:0<1-a^2*c)
    {B:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (D:HasFDerivAt ((rawAmplitudeRadiusStateChart vol G) ∘ freeQuotientAmplitudeRadiusChart) B (a,c)):
    let R:=freeQuotientHorizonRadius a c
    realPlaneMapDet B= -(vol*R^5*Real.sqrt R*a^2/(4*G)):=by
  let R:=freeQuotientHorizonRadius a c
  have rp:0<R:=free_quotient_radius_pos pos
  have E:HasFDerivAt (rawAmplitudeRadiusStateChart vol G)
      (realThermalJacobian 0 (vol*R/(2*G)) (R*Real.sqrt R) ((3/2)*a*Real.sqrt R))
      (freeQuotientAmplitudeRadiusChart (a,c)):=raw_amplitude_radius_state_derivative rp
  have J:=E.comp (a,c) (free_quotient_amplitude_radius_chart_fderiv pos)
  rw [D.unique J,real_plane_map_det_mul,real_plane_map_det_thermal,real_plane_map_det_thermal]
  ring

theorem actual_free_quotient_physical_state_det_scaling
    {N vol G a c χ₀ κ:ℝ} {P Q:(ℝ×ℝ)→ℝ}
    (vp:0<vol) (gp:0<G) (an:a≠0) (pos:0<1-a^2*c)
    (PD:DifferentiableAt ℝ P (a^2,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    {Φ F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (Φ (a,c)))
    (HD:DifferentiableAt ℝ Φ (a,c))
    (FD:DifferentiableAt ℝ F (Φ (a,c))) (SD:DifferentiableAt ℝ S (Φ (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (Φ z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (Φ z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z)):
    let R:=freeQuotientHorizonRadius a c
    O.response.stateDet=2*G*N*a^2*freeQuotientTemperatureRatioMinor P Q a c/(Real.pi*vol*R^4):=by
  obtain ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets FD SD
  let L:=fderiv ℝ Φ (a,c)
  let A:=(O.response.horizonSourceJacobian O.p O.u).comp L
  let B:=(O.response.horizonStateJacobian O.p O.u).comp L
  have AJ:HasFDerivAt (freeQuotientMeasuredSources P Q χ₀ κ) A (a,c):=
    (FJ.comp (a,c) HD.hasFDerivAt).congr_of_eventuallyEq (Fread.mono fun _ e=>e.symm)
  have BJ:HasFDerivAt ((rawAmplitudeRadiusStateChart vol G) ∘ freeQuotientAmplitudeRadiusChart) B (a,c):=
    (SJ.comp (a,c) HD.hasFDerivAt).congr_of_eventuallyEq (Sread.mono fun _ e=>e.symm)
  let R:=freeQuotientHorizonRadius a c
  have rp:0<R:=free_quotient_radius_pos pos
  have b:=free_quotient_extensive_state_raw_det_exact pos BJ
  have bn:realPlaneMapDet B≠0:=by
    rw [b]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero vp.ne' (pow_ne_zero 5 rp.ne'))
      (Real.sqrt_pos.mpr rp).ne') (pow_ne_zero 2 an)) (mul_ne_zero (by norm_num) gp.ne'))
  obtain ⟨_,_,det⟩:=O.response.state_hessian_det_from_actual_raw_determinants
    (p:=O.p) (u:=O.u) (L:=L) (A:=A) (B:=B) rfl rfl bn
  rw [det,O.normalization,free_quotient_raw_source_det_at_source_free PD QD pos zero AJ,b]
  change N*((-(2*a^4*R*Real.sqrt R/(4*Real.pi))*freeQuotientTemperatureRatioMinor P Q a c)/
    (-(vol*R^5*Real.sqrt R*a^2/(4*G))))=2*G*N*a^2*freeQuotientTemperatureRatioMinor P Q a c/(Real.pi*vol*R^4)
  field_simp [Real.pi_ne_zero,vp.ne',gp.ne',an,rp.ne',(Real.sqrt_pos.mpr rp).ne'] <;> ring

theorem actual_free_quotient_einstein_state_det_scaling
    {γ vol G a c R Z D:ℝ} (gp:G≠0) (vp:vol≠0)
    (det:D=2*G*(γ*vol/(4*Real.pi*G))*a^2*Z/(Real.pi*vol*R^4)):
    D=γ*a^2*Z/(2*Real.pi^2*R^4):=by
  rw [det]
  by_cases rz:R=0
  · simp [rz]
  field_simp [gp,vp,rz,Real.pi_ne_zero] <;> ring

theorem free_quotient_physical_state_det_rescaled_limit
    {P Q:(ℝ×ℝ)→ℝ} {c₀ γ B₄ L:ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (P0:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Q0:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    Tendsto (fun z:ℝ×ℝ=>γ*freeQuotientTemperatureRatioMinor P Q z.1 z.2/
      (2*Real.pi^2*(freeQuotientHorizonRadius z.1 z.2)^4)) (𝓝 (0,c₀))
      (𝓝 (γ*(B₄-γ*(1+4*L)^2/4)/Real.pi^2)):=by
  have C:=free_quotient_minor_continuous_bald PD QD
  have e:=free_quotient_minor_bald_readout (PD.differentiableAt (by norm_num))
    (QD.differentiableAt (by norm_num)) P0 Q0
  have R0:freeQuotientHorizonRadius 0 c₀=1:=by simp [freeQuotientHorizonRadius]
  have R:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientHorizonRadius z.1 z.2) (0,c₀):=by
    unfold freeQuotientHorizonRadius
    fun_prop (disch:=norm_num)
  have D:ContinuousAt (fun z:ℝ×ℝ=>γ*freeQuotientTemperatureRatioMinor P Q z.1 z.2/
      (2*Real.pi^2*(freeQuotientHorizonRadius z.1 z.2)^4)) (0,c₀):=by
    exact (continuousAt_const.mul C).div (continuousAt_const.mul (R.pow 4))
      (by simp [R0,Real.pi_ne_zero])
  convert D.tendsto using 1
  rw [e,R0]
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms actual_free_quotient_physical_state_det_scaling
#print axioms free_quotient_physical_state_det_rescaled_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
