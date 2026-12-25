import AdS4CFT3.ThermalHairHomogeneousActualStateChartThermodynamicMinimum

/-! # Nearby genuine nonlinear physical curves supply the chart first laws

At each state of a genuine nonlinear two-control family, two actual
physical branches with independent horizon tangents suffice. Their
nearby germs reproduce the physical source/state/Gibbs observables
and their actual ordinary jets give the full first laws. Thus a
separate assumed Fréchet Gibbs or energy first law is unnecessary.
The observation can be furnished by actual raw compact
Einstein--KG branch constructions; actual family smoothness and
nearby independent paths are still explicitly required.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def physicalHorizonEnergyChart (N:ℝ) (G:(ℝ×ℝ)→ℝ) (F S:(ℝ×ℝ)→(ℝ×ℝ)) (x:ℝ×ℝ):ℝ:=
  thermalLegendreEnergy N (G x) (F x) (S x)

theorem horizon_energy_chart_differentiable
    {N:ℝ} {G:(ℝ×ℝ)→ℝ} {F S:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ}
    (GD:DifferentiableAt ℝ G x) (FD:DifferentiableAt ℝ F x) (SD:DifferentiableAt ℝ S x):
    DifferentiableAt ℝ (physicalHorizonEnergyChart N G F S) x:=by
  unfold physicalHorizonEnergyChart thermalLegendreEnergy
  fun_prop

structure GenuineHorizonChartObservation (N:ℝ) (F S:(ℝ×ℝ)→(ℝ×ℝ)) (G:(ℝ×ℝ)→ℝ) (x:ℝ×ℝ) where
  response:RealStaticStateResponse
  normalization:response.N=N
  p:ℝ
  u:ℝ
  A:PhysicalHorizonResponseCurve response p u x (S x)
  B:PhysicalHorizonResponseCurve response p u x (S x)
  independent:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0
  AF:∀ᶠ t in 𝓝 A.t,A.source t=F (A.horizon t)
  BF:∀ᶠ t in 𝓝 B.t,B.source t=F (B.horizon t)
  AS:∀ᶠ t in 𝓝 A.t,A.state t=S (A.horizon t)
  BS:∀ᶠ t in 𝓝 B.t,B.state t=S (B.horizon t)
  AG:∀ᶠ t in 𝓝 A.t,A.gibbs t=G (A.horizon t)
  BG:∀ᶠ t in 𝓝 B.t,B.gibbs t=G (B.horizon t)

namespace GenuineHorizonChartObservation
variable {N:ℝ} {F S:(ℝ×ℝ)→(ℝ×ℝ)} {G:(ℝ×ℝ)→ℝ} {x:ℝ×ℝ}
    (O:GenuineHorizonChartObservation N F S G x)

theorem actual_horizon_chart_jets (D:DifferentiableAt ℝ F x) (SD:DifferentiableAt ℝ S x):
    HasFDerivAt F (O.response.horizonSourceJacobian O.p O.u) x∧
      HasFDerivAt S (O.response.horizonStateJacobian O.p O.u) x:=
  O.A.chart_jets_from_independent_curves O.B D SD O.independent O.AF O.BF O.AS O.BS

include O

theorem actual_horizon_chart_gibbs_first_law
    (D:DifferentiableAt ℝ F x) (GD:DifferentiableAt ℝ G x):
    HasFDerivAt G ((physicalThermalWork (S x) N).comp (fderiv ℝ F x)) x:=by
  have H:=O.A.genuine_horizon_gibbs_jet_from_independent_curves O.B GD O.independent O.AG O.BG
  have FJ:=genuine_chart_derivative_from_independent_curves D O.independent
    O.A.horizon_base O.B.horizon_base O.A.horizon_jet O.B.horizon_jet
    O.A.source_jet O.B.source_jet O.AF O.BF
  rw [FJ.fderiv]
  rw [O.normalization] at H
  exact H

theorem actual_horizon_chart_energy_first_law
    (D:DifferentiableAt ℝ F x) (SD:DifferentiableAt ℝ S x) (GD:DifferentiableAt ℝ G x):
    HasFDerivAt (physicalHorizonEnergyChart N G F S) ((physicalEnergyWork (F x) N).comp (fderiv ℝ S x)) x:=by
  let E:=physicalHorizonEnergyChart N G F S
  have ED:=horizon_energy_chart_differentiable (N:=N) GD D SD
  have AE:∀ᶠ t in 𝓝 O.A.t,O.A.energy t=E (O.A.horizon t):=by
    filter_upwards [O.AF,O.AS,O.AG] with t f s g
    simp [PhysicalHorizonResponseCurve.energy,E,physicalHorizonEnergyChart,O.normalization,f,s,g]
  have BE:∀ᶠ t in 𝓝 O.B.t,O.B.energy t=E (O.B.horizon t):=by
    filter_upwards [O.BF,O.BS,O.BG] with t f s g
    simp [PhysicalHorizonResponseCurve.energy,E,physicalHorizonEnergyChart,O.normalization,f,s,g]
  have H:=O.A.genuine_horizon_energy_jet_from_independent_curves O.B ED D.continuousAt O.independent O.AF O.BF AE BE
  have SJ:=(O.actual_horizon_chart_jets D SD).2
  rw [SJ.fderiv]
  rw [O.normalization] at H
  exact H

omit O

theorem genuine_physical_nearby_horizon_first_laws
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z)):
    ∀ᶠ z in 𝓝 x,
      HasFDerivAt G ((physicalThermalWork (S z) N).comp (fderiv ℝ F z)) z∧
      HasFDerivAt (physicalHorizonEnergyChart N G F S)
        ((physicalEnergyWork (F z) N).comp (fderiv ℝ S z)) z:=by
  filter_upwards [D.eventually (by norm_num),SD.eventually (by norm_num),GD.eventually (by norm_num),obs] with z df ds dg ⟨U⟩
  have df':DifferentiableAt ℝ F z:=df.differentiableAt (by norm_num)
  have ds':DifferentiableAt ℝ S z:=ds.differentiableAt (by norm_num)
  have dg':DifferentiableAt ℝ G z:=dg.differentiableAt (by norm_num)
  exact ⟨U.actual_horizon_chart_gibbs_first_law df' dg',U.actual_horizon_chart_energy_first_law df' ds' dg'⟩

include O

theorem actual_state_chart_minimum_from_genuine_physical_curves
    (un:O.u≠0) (sn:O.response.σ≠0) (an:O.response.αa≠0)
    (D:ContDiffAt ℝ 1 F x) (SD:ContDiffAt ℝ 1 S x) (GD:ContDiffAt ℝ 1 G x)
    (obs:∀ᶠ z in 𝓝 x,Nonempty (GenuineHorizonChartObservation N F S G z))
    (pos:∀s a:ℝ,s≠0∨a≠0→0<O.response.quadratic s a):
    let E:=physicalHorizonEnergyChart N G F S
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S x)=x∧ContDiffAt ℝ 1 g (S x)∧
      (∀ᶠ z in 𝓝 x,g (S z)=z)∧(∀ᶠ y in 𝓝 (S x),S (g y)=y)∧
      HasFDerivAt ((RealStaticStateResponse.physicalEnergyGradientScaling N) ∘ F ∘ g)
        O.response.stateGradientHessian (S x)∧
      (∀ᶠ y in 𝓝 (S x),HasFDerivAt (E ∘ g) (physicalEnergyWork (F (g y)) N) y)∧
      (∀ᶠ y in 𝓝 (S x),y≠S x→E x<E (g y)-physicalEnergyWork (F x) N (y-S x)):=by
  have ⟨FJ,SJ⟩:=O.actual_horizon_chart_jets (D.differentiableAt (by norm_num)) (SD.differentiableAt (by norm_num))
  have H:= (genuine_physical_nearby_horizon_first_laws D SD GD obs).mono fun _ e=>e.2
  rw [←O.normalization] at H
  obtain ⟨g,gx,gc,l,r,hess,law,minimum⟩:=
    O.response.actual_nonlinear_state_chart_thermodynamic_minimum un sn an SD SJ FJ H pos
  rw [O.normalization] at hess law minimum
  exact ⟨g,gx,gc,l,r,hess,law,minimum⟩

end GenuineHorizonChartObservation

#print axioms GenuineHorizonChartObservation.actual_state_chart_minimum_from_genuine_physical_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous
