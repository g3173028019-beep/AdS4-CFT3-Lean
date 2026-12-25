import AdS4CFT3.WilsonThermalProfile
/-! Final classical thermal Wilson endpoint: the integrated solutions
obey the conserved Nambu–Goto equation. No stationary two-graph
worldsheet with a regular turn can have separation beyond the
finite maximum of this family. The physical comparison, normalization,
and short-distance asymptotics are in the imported chain. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem stationary_family {Z t:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    HasDerivAt (fun u=>momentum Z u (turnSlope Z u)) 0 t:=by
  apply (hasDerivAt_const t (sqrt (black Z))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact slope_momentum hz hu

theorem stationary_width_bound:
    ∃ wmax:ℝ,0<wmax ∧
      ∀ Z p q, Z∈Ioo (0:ℝ) 1→Tendsto p (𝓝[<]1) atTop→Tendsto q (𝓝[<]1) atTop→
        (∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>momentum Z u (p u)) 0 t)→
        (∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>momentum Z u (q u)) 0 t)→
        graphWidth Z p q≤wmax:=by
  obtain ⟨z,hz,p,M⟩:=maximal_connected_separation
  refine ⟨width z,p,?_⟩
  intro Z a b hZ ha hb ea eb
  rw [stationary_width hZ ha hb ea eb]
  exact M Z (Ioo_subset_Icc_self hZ)

#print axioms stationary_family
#print axioms stationary_width_bound
end AdS4CFT3.WilsonThermal
