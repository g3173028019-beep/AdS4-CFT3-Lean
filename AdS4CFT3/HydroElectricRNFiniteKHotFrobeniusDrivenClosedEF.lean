import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFHorizonMaxwell
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFEquivalence
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhysicalSourceBoundaryRows
/-!
# Full actual driven original Einstein–Maxwell perturbation through the horizon
The original six-component quadrature reconstructs arbitrary
physical boundary sources from a genuine coupled invariant
fourth graph. It gives the same physical EF readout and true
closed common jets. All sixteen original Einstein and four
Maxwell equations, and the exact original six Dirichlet data,
hold on that common actual source/field graph. No causal sign
assumption is required once the actual radial graph is given.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat DyonicBulk

structure ContinuedDrivenEF (F:PhysicalFamily) (s:ℂ) (M:MetricSources) (G:ElectricSources)
    (N:NormalCoefficients) (ψ ψd v vd:ℝ→ℂ):Prop where
  fourth:PhysicalFourth F s ψ ψd v vd
  UV:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M N ψ ψd v vd
  original:let A:=physicalQuadInput F s ψ ψd v vd
    let m:=originalBoundaryMetric M
    let e:=scaledBoundaryGauge F G
    let P:=quadProfile A (boundaryFree m e)
    FullScaledComponentSolution P (Ioo (0:ℝ) 1)∧
      P.S 0=m.S∧P.Y 0=m.Y∧P.T 0=m.T∧P.X 0=m.X∧P.t 0=e.t∧P.l 0=e.l
  equivalence:∀u∈Ioo (0:ℝ) 1,
    let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A (boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G))
    let E:=(physicalEFInput F s ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i)
  regularMetric:∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix ((physicalEFInput F s ψ ψd v vd).output u) i j)
  regularGauge:∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector ((physicalEFInput F s ψ ψd v vd).output u) i)
  direct:let A:=physicalEFInput F s ψ ψd v vd
    ∃d dd:ℝ→EFComponents,
      let Q:=fun u=>efDensityPert A.a (A.f u) A.s A.k (A.output u) (d u)
      ClosedPolarJets A.output d dd∧
      (∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
        efEinsteinResidual (A.b u) s F.spatialWave (A.output u) (d u) (dd u) i j=0)∧
      (∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,Q u i j=efInvariantDensity F s v vd u i j)∧
      (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,HasDerivAt (fun x=>Q x 1 j) Jd u∧
        s*Q u 0 j+Jd+F.spatialWave*Q u 2 j=0)∧
      (∀j:Fin 4,∃Jd:ℂ,HasDerivWithinAt (fun u=>Q u 1 j) Jd (Iic 1) 1∧
        s*Q 1 0 j+Jd+F.spatialWave*Q 1 2 j=0)

theorem continued_driven_full_EF (F:PhysicalFamily) {s:ℂ} (M:MetricSources) (G:ElectricSources)
    {N:NormalCoefficients} {ψ ψd v vd:ℝ→ℂ} (R:PhysicalFourth F s ψ ψd v vd)
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M N ψ ψd v vd):
    ContinuedDrivenEF F s M G N ψ ψd v vd:=by
  have C:=continued_physical_ef_input_c2_ok F R
  have O:=actual_quad_input_ok F R.second.pair
  have U:=actual_quad_boundary_rows_from_UV F M G B
  let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
  refine ⟨R,B,⟨quadrature_full_original_equations O z,full_component_boundary O U⟩,
    fun u U=>continued_physical_EF_gauge_equivalence F R z U,invariantMetric_c2 C,invariantMaxwell_c2 C,?_⟩
  obtain ⟨d,dd,J,E⟩:=continued_polar_closed_einstein F R
  exact ⟨d,dd,J,E,continued_actual_closed_polar_density F R J,continued_polar_closed_maxwell F R J⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
