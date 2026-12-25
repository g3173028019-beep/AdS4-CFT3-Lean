import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
/-! # Arbitrary physical source rows from the actual coupled UV graph
The exact original quadrature boundary reduction does not require
a causal frequency sign if the true coupled UV trace graph is given.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma actual_quad_boundary_rows_from_UV (F:PhysicalFamily) {s:ℂ} 
    (M:MetricSources) (E:ElectricSources) {P:NormalCoefficients} {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z E s) M P ψ ψd v vd):
    BoundaryRows (physicalQuadInput F s ψ ψd v vd)
      (originalBoundaryMetric M) (scaledBoundaryGauge F E):=by
  let A:=physicalQuadInput F s ψ ψd v vd
  have k:A.K=F.K:=physicalQuad_K F s ψ ψd v vd
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have f0:f F.a 0=1:=by simp [f]
  have phase0:phase F.a s 0=1:=by simp [phase,depth]
  have H0:invariantDen F.a F.K 0=F.K:=by simp [invariantDen]
  have L0:invariantDenD F.a 0=c0 F.a:=by simp [invariantDenD]
  refine ⟨f0,?_,?_,?_⟩
  · change invariantDen F.a F.K 0=A.K
    rw [k,H0]
  · change slopeSch F.a s ψ ψd 0/(F.K:ℂ)+(invariantDenD F.a 0:ℂ)/(A.K:ℂ)*
      (fieldSch F.a s ψ 0/(F.K:ℂ))+4/(A.K:ℂ)*(fieldSch F.a s v 0/(F.K:ℂ))=
        -boundaryInvariantMetric A (originalBoundaryMetric M)/2
    rw [k,L0]
    unfold fieldSch slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have h:boundaryInvariantMetric A (originalBoundaryMetric M)=F.h M s:=by
      unfold boundaryInvariantMetric A originalBoundaryMetric physicalQuadInput PhysicalFamily.h invMetric
      dsimp only
      ring
    rw [h]
    have e:=B.metricSource
    unfold c0
    push_cast
    field_simp [k0] at e ⊢
    linear_combination (norm:=ring) e
  · change slopeSch F.a s v vd 0/(F.K:ℂ)=
      -(F.a:ℂ)*(F.q:ℂ)*((F.q:ℂ)*((F.μ:ℂ)*E.atSource)+F.w s*((F.μ:ℂ)*E.axSource))
    unfold slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have e:=B.electricSource
    unfold PhysicalFamily.z invElectric at e
    field_simp [k0]
    linear_combination (norm:=ring) e


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
