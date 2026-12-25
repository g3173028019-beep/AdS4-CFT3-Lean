import AdS4CFT3.HydroElectricRNFiniteKPolarScaledOriginalEquations
import AdS4CFT3.HydroElectricRNFiniteKPolarActualQuadratureInput
/-!
# Actual global original-component retarded polar solution

For every hot nonneutral RN charge, nonzero real q, closed
causal complex frequency, and arbitrary six longitudinal UV
metric and gauge source components, the actual globally
regular ingoing invariant pair is reconstructed in the
original Schwarzschild radial-gauge component convention.
The four quadratures are global on [0,1), the two remaining
fields are algebraic, and all ten original component
Einstein–Maxwell equations hold at every interior radius.

Both temporal UV source values now follow from the actual
master UV Robin equations; the other four source values
are specified by the quadrature initial constants. The
Schwarzschild coordinate components need not themselves
be bounded at the horizon; the physical ingoing condition
is the actual regular EF invariant pair.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def originalBoundaryMetric (M:MetricSources):BoundaryMetric:=
  ⟨M.xx+M.yy,M.yy,M.tt,M.tx⟩

def scaledBoundaryGauge (F:PhysicalFamily) (A:ElectricSources):BoundaryGauge:=
  ⟨(F.μ:ℂ)*A.atSource,(F.μ:ℂ)*A.axSource⟩

lemma physical_quad_boundary_rows (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (E:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV F.a F.K F.μ s (F.h M s) (F.z E s) M (F.normal S M E) ψ ψd v vd):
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

/-- Every causal boundary source vector has an actual global
radial-gauge component solution, provided by quadratures of
its genuine ingoing polar invariant pair. This is the full
linearized original-component electric Einstein–Maxwell
source problem on the open exterior with actual UV limits. -/
theorem PhysicalFamily.actual_global_original_components (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (E:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z E s) M (F.normal S M E) ψ ψd v vd ∧
      let A:=physicalQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F E)
      let p:=quadProfile A z
      FullScaledComponentSolution p (Ioo (0:ℝ) 1) ∧
      p.S 0=M.xx+M.yy ∧ p.Y 0=M.yy ∧ p.T 0=M.tt ∧ p.X 0=M.tx ∧
      p.t 0=(F.μ:ℂ)*E.atSource ∧ p.l 0=(F.μ:ℂ)*E.axSource ∧
      ContinuousOn p.S (Ico 0 1) ∧ ContinuousOn p.Y (Ico 0 1) ∧
      ContinuousOn p.T (Ico 0 1) ∧ ContinuousOn p.X (Ico 0 1) ∧
      ContinuousOn p.t (Ico 0 1) ∧ ContinuousOn p.l (Ico 0 1):=by
  obtain ⟨ψ,ψd,v,vd,L,B⟩:=F.actual_coupled_invariants S M E
  have O:=actual_quad_input_ok F L
  have U:=physical_quad_boundary_rows F S M E B
  have G:=quadrature_full_original_equations O (boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F E))
  obtain ⟨pS,pY,pT,pX,pt,pl⟩:=full_component_boundary O U
  exact ⟨ψ,ψd,v,vd,L,B,G,pS,pY,pT,pX,pt,pl,quad_profile_continuous O _⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
