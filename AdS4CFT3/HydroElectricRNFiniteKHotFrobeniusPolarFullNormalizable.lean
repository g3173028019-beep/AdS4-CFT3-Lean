import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFHorizonMaxwell
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarOriginUV
/-!
# Full original source-free physical polar perturbation
A genuine normalizable invariant fourth graph reconstructs
the actual original six components with vanishing Dirichlet
sources, and its gauge-equivalent physical EF representative.
The same regular EF jet gives all sixteen Einstein and four
Maxwell equations up to and including the future horizon.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat DyonicBulk

/-- Actual covariant closed EF perturbation and original
Dirichlet representative for the same invariant graph. -/
structure ContinuedNormalizableEF (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  fourth:PhysicalFourth F s ψ ψd v vd
  nonzero:ψ 0≠0∨v 0≠0
  sourceMetric:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0
  sourceElectric:vd 0-s*v 0=0
  original:let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A (boundaryFree zeroPolarMetric zeroPolarGauge)
    FullScaledComponentSolution P (Ioo (0:ℝ) 1) ∧
      P.S 0=0∧P.Y 0=0∧P.T 0=0∧P.X 0=0∧P.t 0=0∧P.l 0=0
  equivalence:∀u∈Ioo (0:ℝ) 1,
    let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A (boundaryFree zeroPolarMetric zeroPolarGauge)
    let E:=(physicalEFInput F s ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i)
  regularMetric:∀i j:Fin 4,
    RadialC2 (fun u=>invariantMetricMatrix ((physicalEFInput F s ψ ψd v vd).output u) i j)
  regularGauge:∀i:Fin 4,
    RadialC2 (fun u=>invariantMaxwellVector ((physicalEFInput F s ψ ψd v vd).output u) i)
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

theorem continued_full_normalizable_EF (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd) (N:ψ 0≠0∨v 0≠0)
    (H:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0)
    (Z:vd 0-s*v 0=0):ContinuedNormalizableEF F s ψ ψd v vd:=by
  have C:=continued_physical_ef_input_c2_ok F R
  refine ⟨R,N,H,Z,continued_actual_zero_dirichlet F R H Z,
    fun u U=>continued_physical_EF_gauge_equivalence F R _ U,
    invariantMetric_c2 C,invariantMaxwell_c2 C,?_⟩
  obtain ⟨d,dd,J,E⟩:=continued_polar_closed_einstein F R
  have D:=continued_actual_closed_polar_density F R J
  have M:=continued_polar_closed_maxwell F R J
  exact ⟨d,dd,J,E,D,M⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
