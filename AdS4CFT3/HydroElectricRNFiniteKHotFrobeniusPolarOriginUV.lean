import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFEquivalence
import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
/-!
# Vanishing six actual original longitudinal Dirichlet sources
With both true polar invariant source rows zero, the original
four quadratures select zero free boundary values. The two
remaining Dirichlet values are exactly zero by the actual
physical source equations, not a gauge artifact.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def zeroPolarMetric:BoundaryMetric:=⟨0,0,0,0⟩
def zeroPolarGauge:BoundaryGauge:=⟨0,0⟩

lemma continued_zero_boundary_rows (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (H:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0)
    (Z:vd 0-s*v 0=0):
    BoundaryRows (physicalQuadInput F s ψ ψd v vd) zeroPolarMetric zeroPolarGauge:=by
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
       -boundaryInvariantMetric A zeroPolarMetric/2
    rw [k,L0]
    unfold fieldSch slopeSch
    rw [phase0,f0]
    simp only [one_mul,inv_one,ofReal_one,mul_one]
    have h:boundaryInvariantMetric A zeroPolarMetric=0:=by simp [boundaryInvariantMetric,zeroPolarMetric]
    rw [h]
    unfold c0
    push_cast
    field_simp [k0] at H ⊢
    ring_nf at H ⊢
    linear_combination (norm:=ring) 2*H
  · change slopeSch F.a s v vd 0/(F.K:ℂ)= -(F.a:ℂ)*(F.q:ℂ)*((F.q:ℂ)*0+F.w s*0)
    unfold slopeSch
    rw [phase0,f0]
    simp [Z]

theorem continued_actual_zero_dirichlet (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd)
    (H:ψd 0-s*ψ 0+(3*(1+(F.a:ℂ))/(F.K:ℂ))*ψ 0+4/(F.K:ℂ)*v 0=0)
    (Z:vd 0-s*v 0=0):
    let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A (boundaryFree zeroPolarMetric zeroPolarGauge)
    FullScaledComponentSolution P (Ioo (0:ℝ) 1)∧
      P.S 0=0∧P.Y 0=0∧P.T 0=0∧P.X 0=0∧P.t 0=0∧P.l 0=0:=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let z:=boundaryFree zeroPolarMetric zeroPolarGauge
  have O:=actual_quad_input_ok F R.second.pair
  have B:=continued_zero_boundary_rows F H Z
  exact ⟨quadrature_full_original_equations O z,full_component_boundary O B⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
