import AdS4CFT3.ThermalHairHomogeneousStaticArealChartFirstJets

/-!
# Complete true nonlinear-family KG mixed jet from joint regularity

The actual radial background scalar momentum is
r²DF φ'. Its parameter derivative equals the genuine
linearized momentum in the original areal equations.
When the actual momentum family is joint C², the
radial/parameter mixed derivative commutes and
supplies the required original static KG tangent.
Together with the ordinary and mixed metric jets,
an actual regular nonlinear path induces the
genuine conserved thermal charge J and forced static
master. No original field equation is dropped or
replaced with a dynamical z=0 condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)
def actualChartMomentumVariation:ℝ→ℂ:=
  linearKGMomentum A.d A.s A.p A.fixedParamBlack A.fixedParamLapse (deriv A.fixedParamScalar)

theorem JointRegularChart.actual_momentumJet (H:A.JointRegularChart)
    (G:BackgroundJets R γ A.d A.s A.p A.b) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>A.trueKGMomentumFamily (x,r)) (A.actualChartMomentumVariation r) t:=by
  have E:=actual_family_static_scalar_momentum_tangent (t:=t) (r:=(r:ℂ))
    (D:=A.d r) (F:=A.blackening t r) (p:=A.p r) (d:=fun x=>A.lapse x r)
    (black:=fun x=>A.blackening x r) (grad:=fun x=>deriv (A.scalar x) r)
    rfl rfl rfl (H.actual_lapseJet A G hr) (H.actual_blackJet A hr) (H.actual_gradientJet A hr)
  apply E.congr_deriv
  unfold actualChartMomentumVariation linearKGMomentum s d
  ring

theorem JointRegularChart.actual_momentumVariation_diff (H:A.JointRegularChart)
    (G:BackgroundJets R γ A.d A.s A.p A.b) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ A.actualChartMomentumVariation r:=by
  have E: DifferentiableAt ℝ (fun y=>deriv (fun x=>A.trueKGMomentumFamily (x,y)) t) r:=
    (family_radial_of_parameter_partial (H.momentumC2 r hr)).differentiableAt
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (H.actual_momentumJet A G hy).deriv.symm

theorem JointRegularChart.actual_momentumRadialJet (H:A.JointRegularChart)
    (G:BackgroundJets R γ A.d A.s A.p A.b) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>deriv (fun y:ℝ=>A.trueKGMomentumFamily (x,y)) r)
      (deriv A.actualChartMomentumVariation r) t:=by
  apply actual_mixed_radial_parameter_jet (H.momentumC2 r hr) (H.actual_momentumVariation_diff A G hr)
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (H.actual_momentumJet A G hy).deriv

theorem JointRegularChart.actual_pathJets (H:A.JointRegularChart)
    (G:BackgroundJets R γ A.d A.s A.p A.b):
    A.PathJets A.fixedParamBlack A.fixedParamLapse A.fixedParamScalar where
  scalarDiff r hr:=H.actual_scalarDiff A hr
  blackDiff r hr:=H.actual_blackDiff A hr
  lapseDiff r hr:=H.actual_lapseDiff A G hr
  lapseJet r hr:=H.actual_lapseJet A G hr
  blackJet r hr:=H.actual_blackJet A hr
  scalarJet r hr:=H.actual_scalarJet A hr
  gradientJet r hr:=H.actual_gradientJet A hr
  densityJet r hr:=H.actual_densityJet A G hr
  radialBlackJet r hr:=H.actual_radialBlackJet A hr
  potentialJet:=H.potentialJet
  forceJet:=H.forceJet
  momentumDiff r hr:=H.actual_momentumVariation_diff A G hr
  momentumRadialJet r hr:=H.actual_momentumRadialJet A G hr

theorem JointRegularChart.actual_chart_static_master
    (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b):
    ∃J:ℂ,(∀r>R,staticArealCharge γ A.d A.s A.p A.fixedParamBlack A.fixedParamScalar r=J)∧
      staticArealForcedMaster R γ J A.d A.s A.p A.M A.fixedParamScalar (deriv A.fixedParamScalar):=
  A.original_static_family_conserved_charge G (H.actual_pathJets A G)

end StaticArealFamily

#print axioms StaticArealFamily.JointRegularChart.actual_chart_static_master
end AdS4CFT3.Scalar.Thermal.Homogeneous
