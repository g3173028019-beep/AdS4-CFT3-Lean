import AdS4CFT3.DiskQESAngularClosedModeHeightFromEnergy

/-!
# Endpoint traces intrinsic to the actual closed physical mode contract
For positive modes the physical cubic UV contract forces
the actual closed height zero at the rim; genuine finite
angular and radial energies force the actual approached
axis height zero. Continuity on the closed chart makes the
axis value agree, rather than silently permitting a
different endpoint representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_physical_positive_mode_endpoint_trace {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v):
    v 0=0 ∧ v 1=0 ∧ Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,K0,B⟩:=G.uvCubic
  have Z:v 0=0:=by
    have E:=B 0 ⟨le_rfl,zero_le_one⟩
    simp only [zero_pow (by decide : (3:ℕ)≠0),mul_zero,abs_nonpos_iff] at E
    exact E
  obtain ⟨R,A⟩:=actual_closed_mode_energy_components G
  have T0:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0):=finite_positive_mode_actual_rim_zero Q G.equation.jets R A
  have T1:=finite_positive_mode_actual_axis_zero Q G.equation.jets R A
  have C:ContinuousWithinAt v (Icc (0:ℝ) 1) 1:=G.heightCont 1 ⟨zero_le_one,le_rfl⟩
  have T2:Tendsto v (𝓝[<] (1:ℝ)) (𝓝 (v 1)):=C.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  exact ⟨Z,tendsto_nhds_unique T2 T1,T0⟩

#print axioms actual_physical_positive_mode_endpoint_trace
end AdS4CFT3.DiskQES.Angular
