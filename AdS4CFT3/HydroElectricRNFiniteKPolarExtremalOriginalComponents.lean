import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalQuadratureInput
import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
/-!
# Actual extremal original Schwarzschild component solution

All six independent physical UV source components and all
original Einstein-Maxwell component rows are reconstructed
from the genuine extremal coupled invariants. The four
quadrature constants enforce the four free UV source entries;
the remaining two source entries follow from independent
physical Robin row identities.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

def extremeBoundaryGauge (F:ExtremePhysicalFamily) (A:ElectricSources):BoundaryGauge:=
  ⟨(F.μ:ℂ)*A.atSource,(F.μ:ℂ)*A.axSource⟩

lemma extreme_quad_boundary_rows (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    (M:MetricSources) (E:ElectricSources) {ψ ψd v vd:ℝ→ℂ}
    (B:CoupledUV 3 F.K F.μ s (F.h s M) (F.z s E) M (F.normalFromPair s M E ψ v) ψ ψd v vd):
    BoundaryRows (extremeQuadInput F s ψ ψd v vd)
      (originalBoundaryMetric M) (extremeBoundaryGauge F E):=by
  let A:=extremeQuadInput F s ψ ψd v vd
  have k:A.K=F.K:=extremeQuad_K F s ψ ψd v vd
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have f0:f 3 0=1:=by simp [f]
  have phase0:phase 3 s 0=1:=by simp [phase,depth]
  have H0:invariantDen 3 F.K 0=F.K:=by simp [invariantDen]
  have L0:invariantDenD 3 0=c0 3:=by simp [invariantDenD]
  refine ⟨f0,?_,?_,?_⟩
  · change invariantDen 3 F.K 0=A.K
    rw [k,H0]
  · change slopeSch 3 s ψ ψd 0/(F.K:ℂ)+(invariantDenD 3 0:ℂ)/(A.K:ℂ)*
      (fieldSch 3 s ψ 0/(F.K:ℂ))+4/(A.K:ℂ)*(fieldSch 3 s v 0/(F.K:ℂ))=
        -boundaryInvariantMetric A (originalBoundaryMetric M)/2
    rw [k,L0]
    unfold fieldSch slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have h:boundaryInvariantMetric A (originalBoundaryMetric M)=F.h s M:=by
      unfold boundaryInvariantMetric A originalBoundaryMetric extremeQuadInput ExtremePhysicalFamily.h invMetric
      dsimp only
      norm_num <;>ring
    rw [h]
    have e:=B.metricSource
    unfold c0
    push_cast
    field_simp [k0] at e ⊢
    norm_num at e ⊢
    linear_combination (norm:=ring) e
  · change slopeSch 3 s v vd 0/(F.K:ℂ)=
      -(3:ℂ)*(F.q:ℂ)*((F.q:ℂ)*((F.μ:ℂ)*E.atSource)+F.w s*((F.μ:ℂ)*E.axSource))
    unfold slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have e:=B.electricSource
    unfold ExtremePhysicalFamily.z invElectric at e
    field_simp [k0]
    linear_combination (norm:=ring) e

/-- Every causal boundary source vector has an actual global
radial-gauge component solution, provided by quadratures of
its genuine ingoing polar invariant pair. This is the full
linearized original-component electric Einstein–Maxwell
source problem on the open exterior with actual UV limits. -/
theorem ExtremePhysicalFamily.actual_extremal_original_components (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (E:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s E) M (F.normalFromPair s M E ψ v) ψ ψd v vd ∧
      let A:=extremeQuadInput F s ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F E)
      let p:=quadProfile A z
      FullScaledComponentSolution p (Ioo (0:ℝ) 1) ∧
      p.S 0=M.xx+M.yy ∧ p.Y 0=M.yy ∧ p.T 0=M.tt ∧ p.X 0=M.tx ∧
      p.t 0=(F.μ:ℂ)*E.atSource ∧ p.l 0=(F.μ:ℂ)*E.axSource ∧
      ContinuousOn p.S (Ico 0 1) ∧ ContinuousOn p.Y (Ico 0 1) ∧
      ContinuousOn p.T (Ico 0 1) ∧ ContinuousOn p.X (Ico 0 1) ∧
      ContinuousOn p.t (Ico 0 1) ∧ ContinuousOn p.l (Ico 0 1):=by
  obtain ⟨ψ,ψd,v,vd,L,B,_⟩:=F.actual_coupled_extremal S s0 M E
  have O:=extreme_quad_input_ok F L
  have U:=extreme_quad_boundary_rows F S s0 M E B
  have G:=quadrature_full_original_equations O (boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F E))
  obtain ⟨pS,pY,pT,pX,pt,pl⟩:=full_component_boundary O U
  exact ⟨ψ,ψd,v,vd,L,B,G,pS,pY,pT,pX,pt,pl,quad_profile_continuous O _⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
