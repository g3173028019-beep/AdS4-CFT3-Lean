import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualGibbsCriticalScales
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientNearBaldThermodynamicMinimum

/-! # All actual static susceptibilities of the genuine source-free chart

At a realized true two-control Einstein--KG free-quotient
saddle, use its actual ordinary nonlinear geometric-source
chart and its measured BF/temperature quotients. The fixed
entropy scalar and thermal cross slopes derive from the same
physical chart path, and the exact raw determinant readouts
give the heat stiffness and the three scaled physical Gibbs
responses. This is a single physical-chart connection of
the critical response algebra; no additional fixed-radius
curve, Hessian entry or susceptibility is independently assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_free_quotient_complete_chart_gibbs_readouts
    {N vol G a c χ₀ κ:ℝ} {P Q H:(ℝ×ℝ)→ℝ}
    (Np:0<N) (vp:0<vol) (gp:0<G) (an:a≠0) (pos:0<1-a^2*c)
    (HD:DifferentiableAt ℝ H (a,c))
    (PD:DifferentiableAt ℝ P (a^2,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    (minor:0<freeQuotientTemperatureRatioMinor P Q a c)
    (curv:freeQuotientFixedEntropyCurvatureCoeff P a c<0)
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (freeQuotientPhysicalHorizonChart H (a,c)))
    (FD:DifferentiableAt ℝ F (freeQuotientPhysicalHorizonChart H (a,c)))
    (SD:DifferentiableAt ℝ S (freeQuotientPhysicalHorizonChart H (a,c)))
    (ED:DifferentiableAt ℝ E (freeQuotientPhysicalHorizonChart H (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (freeQuotientPhysicalHorizonChart H z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (freeQuotientPhysicalHorizonChart H z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z))
    (recip:O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)):
    let R:=freeQuotientHorizonRadius a c
    let p:=freeQuotientFixedEntropyCurvatureCoeff P a c
    let q:=freeQuotientFixedEntropyCurvatureCoeff Q a c
    let Z:=freeQuotientTemperatureRatioMinor P Q a c
    O.response.hSS=freeQuotientHeatStiffness N vol G R Z p q∧
      -O.response.gibbsTT= -(Real.pi*vol*R^4*p)/(G*Z)∧
      a*O.response.gibbsTj=vol*R^3*q/(4*G*Real.sqrt R*Z)∧
      a^2*(-O.response.gibbsjj/N)=Real.pi*vol*R^4*O.response.hSS/(2*G*Z):=by
  let Φ:=freeQuotientPhysicalHorizonChart H
  have ΦD:DifferentiableAt ℝ Φ (a,c):=(free_quotient_physical_horizon_chart_fderiv HD pos).differentiableAt
  have ⟨un,sn,αn,detp⟩:=actual_free_quotient_state_hessian_from_measured_sources vp gp an pos PD QD zero minor O ΦD FD SD Fread Sread Np
  have ⟨_,Hα⟩:=actual_free_quotient_fixed_entropy_curvature_from_chart an pos HD PD zero O FD SD ED Fread Sread
  have ⟨_,cross⟩:=actual_free_quotient_thermal_cross_stiffness_from_chart an pos HD QD O FD SD ED Fread Sread
  have det:=actual_free_quotient_physical_state_det_scaling vp gp an pos PD QD zero O ΦD FD SD Fread Sread
  have sym:=O.response.state_hessian_symmetric sn αn recip
  have rp:=free_quotient_radius_pos pos
  have HS:=actual_free_quotient_heat_stiffness_readout O.response Np vp gp rp an curv.ne sym Hα cross det
  exact ⟨HS,actual_free_quotient_gibbs_scaled_readouts O.response O.normalization Np vp gp rp an minor.ne' sn αn recip Hα cross det⟩

theorem actual_near_bald_complete_chart_gibbs_readouts
    {N vol G γ c₀ χ₀ κ B₄ L:ℝ}
    (Np:0<N) (vp:0<vol) (gp:0<G) (g0:0≤γ)
    (Bcan:0<B₄-γ*(1+4*L)^2/4)
    {P Q H:(ℝ×ℝ)→ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (HC:ContDiffAt ℝ 1 H (0,c₀))
    (Pslice:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Qslice:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    let Φ:=freeQuotientPhysicalHorizonChart H
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→0<1-z.1^2*z.2→
      κ=freeQuotientMeasuredRatio P χ₀ z→
      ∀(F S:(ℝ×ℝ)→(ℝ×ℝ)) (E:(ℝ×ℝ)→ℝ),
      ∀O:GenuineHorizonChartObservation N F S E (Φ z),
      DifferentiableAt ℝ F (Φ z)→DifferentiableAt ℝ S (Φ z)→DifferentiableAt ℝ E (Φ z)→
      (∀ᶠ w in 𝓝 z,F (Φ w)=freeQuotientMeasuredSources P Q χ₀ κ w)→
      (∀ᶠ w in 𝓝 z,S (Φ w)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart w))→
      O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)→
      let R:=freeQuotientHorizonRadius z.1 z.2
      let p:=freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2
      let q:=freeQuotientFixedEntropyCurvatureCoeff Q z.1 z.2
      let Z:=freeQuotientTemperatureRatioMinor P Q z.1 z.2
      O.response.hSS=freeQuotientHeatStiffness N vol G R Z p q∧
      -O.response.gibbsTT= -(Real.pi*vol*R^4*p)/(G*Z)∧
      z.1*O.response.gibbsTj=vol*R^3*q/(4*G*Real.sqrt R*Z)∧
      z.1^2*(-O.response.gibbsjj/N)=Real.pi*vol*R^4*O.response.hSS/(2*G*Z):=by
  let Φ:=freeQuotientPhysicalHorizonChart H
  have Bp:0<B₄:=by
    have h:0≤γ*(1+4*L)^2/4:=by positivity
    linarith
  have sign:=free_quotient_fixed_entropy_coeff_negative_near_bald Bp PD Pslice
  have minor:=actual_canonical_quartic_positive_minor Bcan PD QD Pslice Qslice
  have C:ContinuousAt (fun z:ℝ×ℝ=>(z.1^2,z.2)) (0,c₀):=by fun_prop
  have rt:Tendsto (fun z:ℝ×ℝ=>(z.1^2,z.2)) (𝓝 ((0:ℝ),c₀)) (𝓝 ((0:ℝ),c₀)):=by simpa using C.tendsto
  filter_upwards [sign,minor,rt.eventually (PD.eventually (by norm_num)),
    rt.eventually (QD.eventually (by norm_num)),HC.eventually (by norm_num)] with z sign0 minor0 dp dq dh
  rcases z with ⟨a,c⟩
  intro an pos zero F S E O FD SD ED Fread Sread recip
  exact actual_free_quotient_complete_chart_gibbs_readouts Np vp gp an pos (dh.differentiableAt (by norm_num))
    (dp.differentiableAt (by norm_num)) (dq.differentiableAt (by norm_num))
    zero minor0 sign0 O FD SD ED Fread Sread recip

#print axioms actual_free_quotient_complete_chart_gibbs_readouts
#print axioms actual_near_bald_complete_chart_gibbs_readouts
end AdS4CFT3.Scalar.Thermal.Homogeneous
