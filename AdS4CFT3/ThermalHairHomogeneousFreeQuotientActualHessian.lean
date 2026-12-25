import AdS4CFT3.ThermalHairHomogeneousFreeQuotientRawStateDet
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredSourceDet
import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation

/-! # Actual physical Hessian from measured free-quotient two-control sources

The nearby source readout, measured true gravity and BF-ratio
coefficients, true area and BF amplitude, and two genuine nonlinear
physical curves identify ordinary Fréchet derivatives in a raw
branch chart. A nondegenerate coordinate map does not need to be
assumed separately: the explicit physical extensive determinant
is negative for every nonzero amplitude and positive radius.
The raw source determinant is negative from the actual positive
measured temperature/ratio minor. Hence their ratio with physical
normalization N is the positive determinant of the true canonical
state Hessian. With actual reciprocity and fixed-entropy scalar
curvature this gives its strict positive quadratic form.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_free_quotient_state_hessian_from_measured_sources
    {N vol G a c χ₀ κ:ℝ} {P Q:(ℝ×ℝ)→ℝ}
    (vp:0<vol) (gp:0<G) (an:a≠0) (pos:0<1-a^2*c)
    (PD:DifferentiableAt ℝ P (a^2,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    (minor:0<freeQuotientTemperatureRatioMinor P Q a c)
    {Φ F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (Φ (a,c)))
    (HD:DifferentiableAt ℝ Φ (a,c))
    (FD:DifferentiableAt ℝ F (Φ (a,c))) (SD:DifferentiableAt ℝ S (Φ (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (Φ z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (Φ z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z))
    (Np:0<N):
    O.u≠0∧O.response.σ≠0∧O.response.αa≠0∧0<O.response.stateDet:=by
  obtain ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets FD SD
  let L:=fderiv ℝ Φ (a,c)
  let A:=(O.response.horizonSourceJacobian O.p O.u).comp L
  let B:=(O.response.horizonStateJacobian O.p O.u).comp L
  have AJ:HasFDerivAt (freeQuotientMeasuredSources P Q χ₀ κ) A (a,c):=
    (FJ.comp (a,c) HD.hasFDerivAt).congr_of_eventuallyEq (Fread.mono fun _ e=>e.symm)
  have BJ:HasFDerivAt ((rawAmplitudeRadiusStateChart vol G) ∘ freeQuotientAmplitudeRadiusChart) B (a,c):=
    (SJ.comp (a,c) HD.hasFDerivAt).congr_of_eventuallyEq (Sread.mono fun _ e=>e.symm)
  obtain ⟨B',bj,bneg⟩:=free_quotient_extensive_state_raw_derivative_negative vp gp an pos
  have b:B=B':=BJ.unique bj
  have bn:realPlaneMapDet B<0:=by rwa [b]
  let R:=freeQuotientHorizonRadius a c
  have rp:0<R:=free_quotient_radius_pos pos
  have ap:0<2*a^4*R*Real.sqrt R/(4*Real.pi):=by positivity
  have aneg:realPlaneMapDet A<0:=by
    rw [free_quotient_raw_source_det_at_source_free PD QD pos zero AJ]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ap) minor
  have Npos:0<O.response.N:=by rwa [O.normalization]
  obtain ⟨sn,an',det⟩:=O.response.state_hessian_det_from_actual_raw_determinants
    (p:=O.p) (u:=O.u) (L:=L) (A:=A) (B:=B) rfl rfl bn.ne
  have un:O.u≠0:=by
    intro u0
    have bz:realPlaneMapDet B=0:=by
      rw [show B=(O.response.horizonStateJacobian O.p O.u).comp L from rfl,
        real_plane_map_det_mul,O.response.horizon_state_det_readout,u0]
      ring
    exact bn.ne bz
  exact ⟨un,sn,an',by rw [det];exact mul_pos Npos (div_pos_of_neg_of_neg aneg bn)⟩

theorem actual_free_quotient_state_hessian_positive_from_measured_sources
    {N vol G a c χ₀ κ:ℝ} {P Q:(ℝ×ℝ)→ℝ}
    (vp:0<vol) (gp:0<G) (an:a≠0) (pos:0<1-a^2*c)
    (PD:DifferentiableAt ℝ P (a^2,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    (minor:0<freeQuotientTemperatureRatioMinor P Q a c)
    {Φ F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (Φ (a,c)))
    (HD:DifferentiableAt ℝ Φ (a,c))
    (FD:DifferentiableAt ℝ F (Φ (a,c))) (SD:DifferentiableAt ℝ S (Φ (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (Φ z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (Φ z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z))
    (Np:0<N) (curv:0<O.response.hαα)
    (recip:O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)):
    O.u≠0∧O.response.σ≠0∧O.response.αa≠0∧
      ∀s t:ℝ,s≠0∨t≠0→0<O.response.quadratic s t:=by
  obtain ⟨un,sn,an',det⟩:=actual_free_quotient_state_hessian_from_measured_sources
    vp gp an pos PD QD zero minor O HD FD SD Fread Sread Np
  exact ⟨un,sn,an',(O.response.positive_quadratic_iff (O.response.state_hessian_symmetric sn an' recip)).mpr ⟨curv,det⟩⟩

#print axioms actual_free_quotient_state_hessian_from_measured_sources
#print axioms actual_free_quotient_state_hessian_positive_from_measured_sources
end AdS4CFT3.Scalar.Thermal.Homogeneous
