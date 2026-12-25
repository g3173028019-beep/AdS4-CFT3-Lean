import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualThermalCrossSlope
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientTrueFixedRadiusChartCurve

/-! # True thermal cross stiffness from the same nonlinear chart

Pull back the true physical chart along (t,a²c/t²), with no
extra hypothetical fixed-entropy branch. The actual measured
gravity readout along the true fixed-radius path and the actual
BF amplitude derivative identify H_Sα exactly.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_free_quotient_thermal_cross_stiffness_from_chart
    {N vol G a c χ₀ κ:ℝ} {P Q H:(ℝ×ℝ)→ℝ}
    (an:a≠0) (pos:0<1-a^2*c)
    (HD:DifferentiableAt ℝ H (a,c)) (QD:DifferentiableAt ℝ Q (a^2,c))
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (freeQuotientPhysicalHorizonChart H (a,c)))
    (FD:DifferentiableAt ℝ F (freeQuotientPhysicalHorizonChart H (a,c)))
    (SD:DifferentiableAt ℝ S (freeQuotientPhysicalHorizonChart H (a,c)))
    (ED:DifferentiableAt ℝ E (freeQuotientPhysicalHorizonChart H (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (freeQuotientPhysicalHorizonChart H z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (freeQuotientPhysicalHorizonChart H z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z)):
    let R:=freeQuotientHorizonRadius a c
    O.response.αa≠0∧O.response.hSα=a*freeQuotientFixedEntropyCurvatureCoeff Q a c/(2*Real.pi*R*Real.sqrt R):=by
  let R:=freeQuotientHorizonRadius a c
  let Φ:=freeQuotientPhysicalHorizonChart H
  let v:=freeQuotientFixedRadiusRawPath a c
  obtain ⟨U,ut,fix,h,F0,S0⟩:=free_quotient_chart_fixed_radius_physical_curve an pos HD O FD SD ED
  have vd:HasDerivAt v (1,-2*c/a) a:=free_quotient_fixed_radius_raw_path_jet an
  have vt:=vd.continuousAt.tendsto
  have v0:v a=(a,c):=free_quotient_fixed_radius_raw_path_base an
  rw [v0] at vt
  have sn:∀ᶠ s in 𝓝 a,s≠0:=isOpen_ne.mem_nhds an
  have αread:∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s:=by
    rw [ut]
    filter_upwards [vt.eventually Sread,sn] with s e ns
    rw [S0]
    change (S (Φ (v s))).2=_
    rw [e]
    change freeQuotientHorizonRadius s (freeQuotientFixedRadiusShape a c s)*
      Real.sqrt (freeQuotientHorizonRadius s (freeQuotientFixedRadiusShape a c s))*s=_
    rw [free_quotient_fixed_radius_exact ns]
  have Tread:∀ᶠ s in 𝓝 U.t,(U.source s).1=freeQuotientFixedRadiusTemperature Q a c s:=by
    rw [ut]
    filter_upwards [vt.eventually Fread] with s e
    rw [F0]
    change (F (Φ (v s))).1=_
    rw [e]
    rfl
  exact actual_fixed_radius_free_quotient_temperature_cross_stiffness U
    (free_quotient_radius_pos pos) an QD ut fix αread Tread

#print axioms actual_free_quotient_thermal_cross_stiffness_from_chart
end AdS4CFT3.Scalar.Thermal.Homogeneous
