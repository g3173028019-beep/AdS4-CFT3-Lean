import AdS4CFT3.DiskQESCovariantRadialSmallSlopeRegularity
import AdS4CFT3.DiskQESCovariantRadialPrimitivePhysical

/-! # Actual admissible two-normal physical graphs for independent radial sources

The small fixedpoint now realizes literal physical finite graphs
for both height and time, each with true cubic UV behavior and
finite radial gradient energy. Their actual pulled-back Lorentzian
determinant is positive throughout the physical interior.
Along with the two derived Hamilton Euler equations this is a
constructive coupled stationary solution. It does not identify
unrestricted HRT or assert a global spatial minimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.spatialGraph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t _φ : ℝ):ℝ:=S.height t
def SmallActualCovariantRadialSolution.temporalGraph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t _φ : ℝ):ℝ:=S.time t

theorem SmallActualCovariantRadialSolution.spatial_graph_primitive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.spatialGraph=radialClosedPrimitiveGraph S.spaceSlope := by
  unfold spatialGraph SmallActualCovariantRadialSolution.height radialClosedPrimitiveGraph
  rw [S.fixed_components.1]

theorem SmallActualCovariantRadialSolution.temporal_graph_primitive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.temporalGraph=radialClosedPrimitiveGraph S.timeSlope:=rfl

theorem SmallActualCovariantRadialSolution.finite_graphs {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    PhysicalFiniteGraph S.spatialGraph ∧ PhysicalFiniteGraph S.temporalGraph ∧
    CirclePeriodicGraph S.spatialGraph ∧ CirclePeriodicGraph S.temporalGraph := by
  rw [S.spatial_graph_primitive,S.temporal_graph_primitive]
  have P:∀t:RadialClosedChart,|S.spaceSlope t|≤(1/8)*(t:ℝ)^2:=by
    intro t;linarith only [(S.actual_slope_bounds t).1]
  have A:∀t:RadialClosedChart,|S.timeSlope t|≤(1/4)*(t:ℝ)^2:=by
    intro t;linarith only [(S.actual_slope_bounds t).2]
  exact ⟨radial_closed_primitive_finite_physical_graph _ (by norm_num) P (fun t T=>(S.slopes_differentiable T).1),
    radial_closed_primitive_finite_physical_graph _ (by norm_num) A (fun t T=>(S.slopes_differentiable T).2),fun _ _=>rfl,fun _ _=>rfl⟩

theorem SmallActualCovariantRadialSolution.physical_jets {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial S.spatialGraph t φ=deriv S.height t ∧ graphAngular S.spatialGraph t φ=0 ∧
    graphRadial S.temporalGraph t φ=deriv S.time t ∧ graphAngular S.temporalGraph t φ=0 :=
  ⟨rfl,deriv_const _ _,rfl,deriv_const _ _⟩

theorem SmallActualCovariantRadialSolution.strict_physical_spacelike {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    0<determinant t (S.spatialGraph t φ)
      (graphRadial S.spatialGraph t φ) (graphAngular S.spatialGraph t φ)
      (graphRadial S.temporalGraph t φ) (graphAngular S.temporalGraph t φ) := by
  obtain ⟨P,Q,A,B⟩:=S.physical_jets T φ
  rw [P,Q,A,B]
  exact (S.actual_inverse T).1

theorem SmallActualCovariantRadialSolution.strong_radial_stationarity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (fun s=>radialCovariantSpatialCurrent s (S.height s) (deriv S.height s) (deriv S.time s)) t=
      deriv S.time t*radialCovariantTemporalCurrent t (S.height t) (deriv S.height t) (deriv S.time t)+
        radialClosedHeightExtension Fs t ∧
    deriv (fun s=>radialCovariantTemporalCurrent s (S.height s) (deriv S.height s) (deriv S.time s)) t=
      -radialClosedHeightExtension Ft t := by
  have E:=S.tail_derivatives T
  obtain ⟨_,R,A⟩:=S.actual_inverse T
  rw [←(S.height_derivatives T).2.deriv,←A] at E
  have F:(fun s=>radialCovariantSpatialCurrent s (S.height s) (deriv S.height s) (deriv S.time s))=ᶠ[𝓝 t] S.Js:=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s U
    exact (S.actual_inverse U).2.1
  have G:(fun s=>radialCovariantTemporalCurrent s (S.height s) (deriv S.height s) (deriv S.time s))=ᶠ[𝓝 t] S.Jt:=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s U
    exact (S.actual_inverse U).2.2
  rw [F.deriv_eq,G.deriv_eq]
  exact ⟨E.1.deriv,E.2.deriv⟩

#print axioms SmallActualCovariantRadialSolution.finite_graphs
#print axioms SmallActualCovariantRadialSolution.strong_radial_stationarity
end AdS4CFT3.DiskQES.Covariant
