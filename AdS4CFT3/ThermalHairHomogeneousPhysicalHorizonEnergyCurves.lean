import AdS4CFT3.ThermalHairHomogeneousPhysicalHorizonCurveChart

/-! # Recover the actual energy differential on a genuine two-control horizon family

Undo the physical Legendre transform on a nonlinear curve. The
temperature/Robin-source derivative terms cancel, leaving T δS+N j δα
for the actual energy path. Two independent genuine physical curves
identify the full energy first derivative in a nearby physical chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def physicalEnergyWork (Tj:ℝ×ℝ) (N:ℝ):(ℝ×ℝ)→L[ℝ] ℝ:=
  Tj.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+
    (N*Tj.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

def thermalLegendreEnergy (N:ℝ) (G:ℝ) (Tj Sα:ℝ×ℝ):ℝ:=
  G+Tj.1*Sα.1+N*Tj.2*Sα.2

namespace PhysicalHorizonResponseCurve
variable {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}

def energy (U:PhysicalHorizonResponseCurve M p u x sα) (t:ℝ):ℝ:=
  thermalLegendreEnergy M.N (U.gibbs t) (U.source t) (U.state t)

theorem actual_nonlinear_energy_curve_jet (U:PhysicalHorizonResponseCurve M p u x sα):
    HasDerivAt U.energy (physicalEnergyWork (U.source U.t) M.N
      (M.horizonStateJacobian p u U.tangent)) U.t:=by
  let JP:=M.horizonSourceJacobian p u U.tangent
  let JS:=M.horizonStateJacobian p u U.tangent
  have dT:HasDerivAt (fun t=>(U.source t).1) JP.1 U.t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.source_jet
  have dj:HasDerivAt (fun t=>(U.source t).2) JP.2 U.t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.source_jet
  have dS:HasDerivAt (fun t=>(U.state t).1) JS.1 U.t:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.state_jet
  have da:HasDerivAt (fun t=>(U.state t).2) JS.2 U.t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.state_jet
  have E:HasDerivAt U.energy _ U.t:=(U.gibbs_jet.add (dT.mul dS)).add ((dj.const_mul M.N).mul da)
  apply E.congr_deriv
  rw [U.state_base]
  simp [physicalThermalWork,physicalEnergyWork,JP,JS,smul_eq_mul]
  ring

theorem source_value_eq_of_nearby_chart
    (U:PhysicalHorizonResponseCurve M p u x sα) {F:(ℝ×ℝ)→(ℝ×ℝ)}
    (D:ContinuousAt F x) (E:∀ᶠ s in 𝓝 U.t,U.source s=F (U.horizon s)):
    U.source U.t=F x:=by
  have L:ContinuousAt (F ∘ U.horizon) U.t:=by
    apply ContinuousAt.comp _ U.horizon_jet.continuousAt
    rwa [U.horizon_base]
  exact tendsto_nhds_unique U.source_jet.continuousAt.tendsto (by
    have L0:=L.tendsto
    change Tendsto (F ∘ U.horizon) (𝓝 U.t) (𝓝 (F (U.horizon U.t))) at L0
    rw [U.horizon_base] at L0
    exact L0.congr' (E.mono fun _ h=>h.symm))

theorem genuine_horizon_energy_jet_from_independent_curves
    (A B:PhysicalHorizonResponseCurve M p u x sα)
    {E:(ℝ×ℝ)→ℝ} {F:(ℝ×ℝ)→(ℝ×ℝ)}
    (D:DifferentiableAt ℝ E x) (FD:ContinuousAt F x)
    (ind:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0)
    (AF:∀ᶠ t in 𝓝 A.t,A.source t=F (A.horizon t))
    (BF:∀ᶠ t in 𝓝 B.t,B.source t=F (B.horizon t))
    (AE:∀ᶠ t in 𝓝 A.t,A.energy t=E (A.horizon t))
    (BE:∀ᶠ t in 𝓝 B.t,B.energy t=E (B.horizon t)):
    HasFDerivAt E ((physicalEnergyWork (F x) M.N).comp (M.horizonStateJacobian p u)) x:=by
  have H:=A.actual_nonlinear_energy_curve_jet
  have J:=B.actual_nonlinear_energy_curve_jet
  rw [A.source_value_eq_of_nearby_chart FD AF] at H
  rw [B.source_value_eq_of_nearby_chart FD BF] at J
  exact genuine_chart_derivative_from_independent_curves D ind
    A.horizon_base B.horizon_base A.horizon_jet B.horizon_jet H J AE BE

end PhysicalHorizonResponseCurve

#print axioms PhysicalHorizonResponseCurve.genuine_horizon_energy_jet_from_independent_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous
