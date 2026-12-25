import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFHorizonEinstein
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellHorizon
/-!
# Exact Maxwell displacement of the very same closed EF Einstein jet
The original physical gauge derivatives are the gauge slots of
the chosen closed metric/gauge jet. All displacement entries are
computed from those slots and the actual metric. Their radial
derivative exists at the true future horizon and satisfies each
covariant Maxwell row.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat DyonicBulk

lemma continued_density_using_same_jet {A:EFReadoutInput} {d:ℝ→EFComponents}
    (u:ℝ) (i j:Fin 4):
    efDensityPert A.a (A.f u) A.s A.k (A.output u) (d u) i j=
      efDensityWithSlope A (fun x=>(d x).gaugeV) (fun x=>(d x).gaugeU) u i j:=by
  unfold efDensityWithSlope
  rw [ef_density_components,ef_density_components]
  rfl

theorem continued_actual_closed_polar_density (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd) {d dd:ℝ→EFComponents}
    (J:ClosedPolarJets (physicalEFInput F s ψ ψd v vd).output d dd):
    let A:=physicalEFInput F s ψ ψd v vd
    ∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
      efDensityPert A.a (A.f u) A.s A.k (A.output u) (d u) i j=efInvariantDensity F s v vd u i j:=by
  dsimp only
  let A:=physicalEFInput F s ψ ψd v vd
  have C:=continued_physical_ef_input_c2_ok F R
  have L:=R.second.pair
  let G:=fun u=>(d u).gaugeV
  let V:=fun u=>(d u).gaugeU
  have GC:ContinuousOn G (Ioc 0 1):=(J.all 4).slopeC
  have VC:ContinuousOn V (Ioc 0 1):=(J.all 5).slopeC
  intro u U i j
  rw [continued_density_using_same_jet]
  apply eq_on_horizon (efDensityWithSlope_cont C GC VC i j)
      (efInvariantDensity_cont F s L.vC L.vSlopeC i j) _ u U
  intro x X
  have M:=continued_physical_ef_point_jets F R X
  have dG:G x=efGaugeVD (A.b x) A.k (A.j x) (physicalVdd F s ψ ψd v vd x):=
    ((J.all 4).slope x X).unique (efGaugeV_deriv M)
  have dV:V x= -(physicalVdd F s ψ ψd v vd x)/A.K:=
    ((J.all 5).slope x X).unique (efGaugeU_deriv M)
  change efDensityWithSlope A G V x i j=_
  unfold efDensityWithSlope
  rw [dG,dV]
  exact continued_actualEFDensity_eq F R X i j


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
