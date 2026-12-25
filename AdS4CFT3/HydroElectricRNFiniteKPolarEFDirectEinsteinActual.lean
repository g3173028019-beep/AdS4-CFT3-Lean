import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinActualIndependent
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinSymmetry
/-! All-index actual EF covariant Einstein-Maxwell equations. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

structure ActualEFDirectOn (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  maxwell:ActualEFMaxwellOn F s ψ ψd v vd
  einstein:∃D DD:ℝ→EFComponents,
    ActualEFComponentJets (physicalEFInput F s ψ ψd v vd) D DD∧
    ∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
      let A:=physicalEFInput F s ψ ψd v vd
      efEinsteinResidual (A.b u) s F.spatialWave (A.output u) (D u) (DD u) i j=0

theorem actual_ef_direct_on (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    ActualEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨M,D,DD,C,E⟩:=actual_ef_direct_independent F S L
  refine ⟨M,D,DD,C,?_⟩
  intro u U i j
  obtain ⟨VV,VU,VZ,UU,UZ,ZZ,YY⟩:=E u U
  exact efEinstein_all_zero _ _ _ _ _ _ (ofReal_ne_zero.mpr F.apos.ne')
    (ofReal_ne_zero.mpr U.1.ne') VV VU VZ UU UZ ZZ YY i j

/-- Arbitrary physical UV sources, fully ingoing actual RN pair,
full original component equations, genuine EF C² and all direct
covariant Einstein-Maxwell equations in the regular EF gauge. -/
theorem PhysicalFamily.actual_EF_FullCovariant (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z G s) M (F.normal S M G) ψ ψd v vd∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G)
      let P:=quadProfile A z
      let E:=physicalEFInput F s ψ ψd v vd
      FullScaledComponentSolution P (Ioo (0:ℝ) 1)∧
      (∀i j:Fin 4,RadialC2 (fun u=>invariantMetricMatrix (E.output u) i j))∧
      (∀i:Fin 4,RadialC2 (fun u=>invariantMaxwellVector (E.output u) i))∧
      ActualEFDirectOn F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,P,C,D,_,_⟩:=F.actual_EF_C2 S M G
  exact ⟨ψ,ψd,v,vd,L,B,P,C,D,actual_ef_direct_on F S L⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
