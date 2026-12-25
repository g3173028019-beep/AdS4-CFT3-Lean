import AdS4CFT3.ThermalHairHomogeneousFreeQuotientPhysicalTipChart
import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation
import AdS4CFT3.ThermalHairHomogeneousActualFixedEntropyCubicCurvature
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredSourceDet
import AdS4CFT3.ThermalHairHomogeneousRawAmplitudeRadiusStateChart

/-! # Construct the physical fixed-entropy tangent inside the actual two-control chart

From the genuine nearby two-control nonlinear observables we
take v(t)=(t,a²c/t²). The true areal horizon radius is exactly
constant, not merely stationary to leading order. Pull back
the actual physical horizon, source, state and Gibbs charts
along v. Their canonical ordinary jets follow from the two
genuine independent physical curve germs already furnishing
the chart first laws. The actual BF source/response along v
then supplies the physical Hαα formula without assuming an
additional independent physical fixed-radius curve record.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientFixedRadiusRawPath (a c t:ℝ):ℝ×ℝ:=(t,freeQuotientFixedRadiusShape a c t)

theorem free_quotient_fixed_radius_raw_path_jet {a c:ℝ} (an:a≠0):
    HasDerivAt (freeQuotientFixedRadiusRawPath a c) (1,-2*c/a) a:=
  (hasDerivAt_id' a).prodMk (free_quotient_fixed_radius_shape_derivative an)

theorem free_quotient_fixed_radius_raw_path_base {a c:ℝ} (an:a≠0):
    freeQuotientFixedRadiusRawPath a c a=(a,c):=
  Prod.ext rfl (free_quotient_fixed_radius_shape_base an)

theorem free_quotient_chart_fixed_radius_physical_curve
    {N a c:ℝ} (an:a≠0) (pos:0<1-a^2*c)
    {H:(ℝ×ℝ)→ℝ} (HD:DifferentiableAt ℝ H (a,c))
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (freeQuotientPhysicalHorizonChart H (a,c)))
    (FD:DifferentiableAt ℝ F (freeQuotientPhysicalHorizonChart H (a,c)))
    (SD:DifferentiableAt ℝ S (freeQuotientPhysicalHorizonChart H (a,c)))
    (ED:DifferentiableAt ℝ E (freeQuotientPhysicalHorizonChart H (a,c))):
    let Φ:=freeQuotientPhysicalHorizonChart H
    let x:=Φ (a,c)
    let v:=freeQuotientFixedRadiusRawPath a c
    ∃U:PhysicalHorizonResponseCurve O.response O.p O.u x (S x),
      U.t=a∧U.tangent.2=0∧U.horizon=Φ ∘ v∧U.source=F ∘ Φ ∘ v∧U.state=S ∘ Φ ∘ v:=by
  let Φ:=freeQuotientPhysicalHorizonChart H
  let x:=Φ (a,c)
  let v:=freeQuotientFixedRadiusRawPath a c
  let tangent:ℝ×ℝ:=(1,-2*c/a)
  let R:=freeQuotientHorizonRadius a c
  let Ha:=fderiv ℝ H (a,c) (1,0)
  let Hc:=fderiv ℝ H (a,c) (0,1)
  let J:=realThermalJacobian (H (a,c)+a*Ha) (a*Hc) (R^3*a*c) (R^3*a^2/2)
  have v0:v a=(a,c):=free_quotient_fixed_radius_raw_path_base an
  have vd:HasDerivAt v tangent a:=free_quotient_fixed_radius_raw_path_jet an
  have D:HasFDerivAt Φ J (v a):=by rw [v0];exact free_quotient_physical_horizon_chart_fderiv HD pos
  have h:HasDerivAt (Φ ∘ v) (J tangent) a:=D.comp_hasDerivAt a vd
  have x0:(Φ ∘ v) a=x:=by simp [Function.comp_def,v0,x]
  obtain ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets FD SD
  have GJ:=O.actual_horizon_chart_gibbs_first_law FD ED
  rw [←O.normalization,FJ.fderiv] at GJ
  change HasFDerivAt F (O.response.horizonSourceJacobian O.p O.u) x at FJ
  change HasFDerivAt S (O.response.horizonStateJacobian O.p O.u) x at SJ
  change HasFDerivAt E ((physicalThermalWork (S x) O.response.N).comp (O.response.horizonSourceJacobian O.p O.u)) x at GJ
  have FJ0:HasFDerivAt F (O.response.horizonSourceJacobian O.p O.u) ((Φ ∘ v) a):=by rw [x0];exact FJ
  have SJ0:HasFDerivAt S (O.response.horizonStateJacobian O.p O.u) ((Φ ∘ v) a):=by rw [x0];exact SJ
  have GJ0:HasFDerivAt E ((physicalThermalWork (S x) O.response.N).comp (O.response.horizonSourceJacobian O.p O.u)) ((Φ ∘ v) a):=by rw [x0];exact GJ
  let U:PhysicalHorizonResponseCurve O.response O.p O.u x (S x):={
    t:=a
    horizon:=Φ ∘ v
    source:=F ∘ Φ ∘ v
    state:=S ∘ Φ ∘ v
    gibbs:=E ∘ Φ ∘ v
    tangent:=J tangent
    horizon_base:=x0
    state_base:=by exact congrArg S x0
    horizon_jet:=h
    source_jet:=FJ0.comp_hasDerivAt a h
    state_jet:=SJ0.comp_hasDerivAt a h
    gibbs_jet:=GJ0.comp_hasDerivAt a h }
  refine ⟨U,rfl,?_,rfl,rfl,rfl⟩
  change (J tangent).2=0
  simp [J,tangent,realThermalJacobian,smul_eq_mul]
  field_simp [an] <;> ring

theorem free_quotient_chart_fixed_radius_measured_curve
    {N vol G a c χ₀ κ:ℝ} {P Q H:(ℝ×ℝ)→ℝ}
    (an:a≠0) (pos:0<1-a^2*c)
    (HD:DifferentiableAt ℝ H (a,c))
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (freeQuotientPhysicalHorizonChart H (a,c)))
    (FD:DifferentiableAt ℝ F (freeQuotientPhysicalHorizonChart H (a,c)))
    (SD:DifferentiableAt ℝ S (freeQuotientPhysicalHorizonChart H (a,c)))
    (ED:DifferentiableAt ℝ E (freeQuotientPhysicalHorizonChart H (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (freeQuotientPhysicalHorizonChart H z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (freeQuotientPhysicalHorizonChart H z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z)):
    let R:=freeQuotientHorizonRadius a c
    let χref:=χ₀+Real.log (1-a^2*c)/2
    ∃U:PhysicalHorizonResponseCurve O.response O.p O.u
        (freeQuotientPhysicalHorizonChart H (a,c)) (S (freeQuotientPhysicalHorizonChart H (a,c))),
      U.t=a∧U.tangent.2=0∧
      (∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s)∧
      (∀ᶠ s in 𝓝 U.t,(U.source s).2=freeQuotientFixedRadiusMixedSource P χref κ R a c s):=by
  let R:=freeQuotientHorizonRadius a c
  let χref:=χ₀+Real.log (1-a^2*c)/2
  let Φ:=freeQuotientPhysicalHorizonChart H
  let v:=freeQuotientFixedRadiusRawPath a c
  obtain ⟨U,ut,fix,h,F0,S0⟩:=free_quotient_chart_fixed_radius_physical_curve an pos HD O FD SD ED
  have vd:HasDerivAt v (1,-2*c/a) a:=free_quotient_fixed_radius_raw_path_jet an
  have vt:=vd.continuousAt.tendsto
  have v0:v a=(a,c):=free_quotient_fixed_radius_raw_path_base an
  rw [v0] at vt
  have sn:∀ᶠ s in 𝓝 a,s≠0:=isOpen_ne.mem_nhds an
  refine ⟨U,ut,fix,?_,?_⟩
  · rw [ut]
    filter_upwards [vt.eventually Sread,sn] with s e ns
    rw [S0]
    change (S (Φ (v s))).2=_
    rw [e]
    change freeQuotientHorizonRadius s (freeQuotientFixedRadiusShape a c s)*
      Real.sqrt (freeQuotientHorizonRadius s (freeQuotientFixedRadiusShape a c s))*s=_
    rw [free_quotient_fixed_radius_exact ns]
  · rw [ut]
    filter_upwards [vt.eventually Fread,sn] with s e ns
    rw [F0]
    change (F (Φ (v s))).2=_
    rw [e]
    unfold freeQuotientMeasuredSources freeQuotientMeasuredRatio freeQuotientSquareControl
      freeQuotientFixedRadiusMixedSource freeQuotientFixedRadiusControl
    dsimp [v,freeQuotientFixedRadiusRawPath]
    rw [free_quotient_fixed_radius_exact ns,free_quotient_fixed_radius_shape_constant ns]

theorem actual_free_quotient_fixed_entropy_curvature_from_chart
    {N vol G a c χ₀ κ:ℝ} {P Q H:(ℝ×ℝ)→ℝ}
    (an:a≠0) (pos:0<1-a^2*c)
    (HD:DifferentiableAt ℝ H (a,c)) (PD:DifferentiableAt ℝ P (a^2,c))
    (zero:κ=freeQuotientMeasuredRatio P χ₀ (a,c))
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {E:(ℝ×ℝ)→ℝ}
    (O:GenuineHorizonChartObservation N F S E (freeQuotientPhysicalHorizonChart H (a,c)))
    (FD:DifferentiableAt ℝ F (freeQuotientPhysicalHorizonChart H (a,c)))
    (SD:DifferentiableAt ℝ S (freeQuotientPhysicalHorizonChart H (a,c)))
    (ED:DifferentiableAt ℝ E (freeQuotientPhysicalHorizonChart H (a,c)))
    (Fread:∀ᶠ z in 𝓝 (a,c),F (freeQuotientPhysicalHorizonChart H z)=freeQuotientMeasuredSources P Q χ₀ κ z)
    (Sread:∀ᶠ z in 𝓝 (a,c),S (freeQuotientPhysicalHorizonChart H z)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart z)):
    O.response.αa≠0∧O.response.hαα= -2*N*a^2*freeQuotientFixedEntropyCurvatureCoeff P a c:=by
  obtain ⟨U,ut,fix,αread,jread⟩:=free_quotient_chart_fixed_radius_measured_curve
    an pos HD O FD SD ED Fread Sread
  obtain ⟨n,k⟩:=actual_fixed_radius_free_quotient_curve_curvature U
    (free_quotient_radius_pos pos) an PD zero ut fix αread jread
  rw [O.normalization] at k
  exact ⟨n,k⟩

#print axioms free_quotient_chart_fixed_radius_measured_curve
#print axioms actual_free_quotient_fixed_entropy_curvature_from_chart
end AdS4CFT3.Scalar.Thermal.Homogeneous
