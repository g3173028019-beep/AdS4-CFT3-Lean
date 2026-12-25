import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinActualIndependent
/-!
# Arbitrary UV-source physical direct EF solution

The actual uniquely reconstructed original six-component
solution and all its physical source/normal data coexist with
a genuine EF C² component representative. Its independent
directly computed Einstein equations and complete direct
Maxwell divergence hold on the same actual physical radial
trajectory. This wrapper fixes the family to arbitrary
physical UV source data, rather than merely a supplied pair.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

theorem PhysicalFamily.actual_EF_Independent (F:PhysicalFamily) {s:ℂ}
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
      ActualEFDirectIndependent F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,P,C,D,_,_⟩:=F.actual_EF_C2 S M G
  exact ⟨ψ,ψd,v,vd,L,B,P,C,D,actual_ef_direct_independent F S L⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
