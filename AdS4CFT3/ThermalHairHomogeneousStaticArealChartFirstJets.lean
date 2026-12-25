import AdS4CFT3.ThermalHairHomogeneousActualStaticFamilyTangent
import AdS4CFT3.ThermalHairHomogeneousStaticFamilyMixedJetTransport

/-!
# Actual fixed-areal static family chart supplies its ordinary first and mixed jets

A sufficiently regular physical coordinate chart
evaluates D,F,φ and the true scalar momentum at
(parameter,radius). Their genuine parameter
derivatives define f, the scalar perturbation v and
the normalized lapse perturbation ρ=δD/D. Joint C²
regularity and the proved Schwarz symmetry supply
the ordinary radial mixed jets rather than assuming
them. Potential derivative data are the usual actual
Einstein–KG potential slope and Hessian inputs; the
momentum regularity will discharge the KG mixed jet
in the next small connector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)
def fixedParamBlack (r:ℝ):ℂ:=deriv (fun x=>A.blackening x r) t
def fixedParamScalar (r:ℝ):ℂ:=deriv (fun x=>A.scalar x r) t
def fixedParamLapse (r:ℝ):ℂ:=deriv (fun x=>A.lapse x r) t/A.d r
def trueKGMomentumFamily (z:ℝ×ℝ):ℂ:=
  (z.2:ℂ)^2*A.lapse z.1 z.2*A.blackening z.1 z.2*deriv (A.scalar z.1) z.2

structure JointRegularChart : Prop where
  lapseC2 : ∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.lapse z.1 z.2) (t,r)
  blackC2 : ∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.blackening z.1 z.2) (t,r)
  scalarC2 : ∀r>R,ContDiffAt ℝ 2 (fun z:ℝ×ℝ=>A.scalar z.1 z.2) (t,r)
  momentumC2 : ∀r>R,ContDiffAt ℝ 2 A.trueKGMomentumFamily (t,r)
  potentialJet : ∀r>R,HasDerivAt (fun x=>A.potential x r) (2*γ*A.b r*A.fixedParamScalar r) t
  forceJet : ∀r>R,HasDerivAt (fun x=>A.force x r) (A.M r*A.fixedParamScalar r) t

theorem actual_chart_parameter_jet {Φ:ℝ×ℝ→ℂ} {t r:ℝ}
    (H:DifferentiableAt ℝ Φ (t,r)):
    HasDerivAt (fun x:ℝ=>Φ (x,r)) (deriv (fun x:ℝ=>Φ (x,r)) t) t:=by
  have C:HasDerivAt (fun x:ℝ=>(x,r)) (1,0) t:=(hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have D:=H.hasFDerivAt.comp_hasDerivAt t C
  exact D.congr_deriv D.deriv.symm

theorem JointRegularChart.actual_scalarDiff (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ A.fixedParamScalar r:=
  (family_radial_of_parameter_partial (H.scalarC2 r hr)).differentiableAt

theorem JointRegularChart.actual_blackDiff (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ A.fixedParamBlack r:=
  (family_radial_of_parameter_partial (H.blackC2 r hr)).differentiableAt

theorem JointRegularChart.actual_lapseDiff (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {r:ℝ} (hr:R<r):DifferentiableAt ℝ A.fixedParamLapse r:=
  (family_radial_of_parameter_partial (H.lapseC2 r hr)).differentiableAt.fun_div
    (G.lapse r hr).differentiableAt (G.lapse_ne r hr)

theorem JointRegularChart.actual_scalarJet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>A.scalar x r) (A.fixedParamScalar r) t:=
  actual_chart_parameter_jet ((H.scalarC2 r hr).differentiableAt (by norm_num))

theorem JointRegularChart.actual_blackJet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>A.blackening x r) (A.fixedParamBlack r) t:=
  actual_chart_parameter_jet ((H.blackC2 r hr).differentiableAt (by norm_num))

theorem JointRegularChart.actual_lapseJet (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>A.lapse x r) (A.d r*A.fixedParamLapse r) t:=by
  apply (actual_chart_parameter_jet ((H.lapseC2 r hr).differentiableAt (by norm_num))).congr_deriv
  unfold fixedParamLapse
  field_simp [G.lapse_ne r hr]

theorem JointRegularChart.actual_gradientJet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>deriv (A.scalar x) r) (deriv A.fixedParamScalar r) t:=
  actual_mixed_radial_parameter_jet (H.scalarC2 r hr) (H.actual_scalarDiff A hr)
    (Eventually.of_forall (fun _=>rfl))

theorem JointRegularChart.actual_radialBlackJet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>deriv (A.blackening x) r) (deriv A.fixedParamBlack r) t:=
  actual_mixed_radial_parameter_jet (H.blackC2 r hr) (H.actual_blackDiff A hr)
    (Eventually.of_forall (fun _=>rfl))

theorem JointRegularChart.actual_densityJet (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>deriv (A.lapse x) r)
      (deriv A.d r*A.fixedParamLapse r+A.d r*deriv A.fixedParamLapse r) t:=by
  apply actual_mixed_lapse_normalized_parameter_jet (H.lapseC2 r hr) (G.lapse r hr).differentiableAt
    (H.actual_lapseDiff A G hr)
  filter_upwards [Ioi_mem_nhds hr] with y hy
  exact (H.actual_lapseJet A G hy).deriv

end StaticArealFamily

#print axioms StaticArealFamily.JointRegularChart.actual_densityJet
#print axioms StaticArealFamily.JointRegularChart.actual_gradientJet
end AdS4CFT3.Scalar.Thermal.Homogeneous
