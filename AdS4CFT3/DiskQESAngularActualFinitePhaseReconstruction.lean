import AdS4CFT3.DiskQESAngularWeakPhasePairProjection

/-!
# Actual finite classical real Fourier reconstruction graph
Each positive pair is normalized by 1/π; its literal graph
is the sum of actual cosine and sine phase modes. A finite
family of these graphs added to any actual periodic mean
is a genuine physical periodic graph, with exact physical
gradient equal to the corresponding finite Hilbert sum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalPhasePairGraph (q : ℕ) (v w : ℝ→ℝ) :=
  scalePhysicalGraph (1/π) (sumPhysicalGraph (singlePhaseModeGraph q 0 v)
    (singlePhaseModeGraph q (0-π/2) w))

theorem actual_phase_pair_graph_physical {q : ℕ} {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w):
    PhysicalFiniteGraph (physicalPhasePairGraph q v w):=
  physical_graph_scale _ (physical_graph_add (single_phase_graph_physical G 0)
    (single_phase_graph_physical K (0-π/2)))

theorem actual_phase_pair_graph_periodic (q : ℕ) (v w : ℝ→ℝ):
    CirclePeriodicGraph (physicalPhasePairGraph q v w):=
  circle_periodic_scale _ (circle_periodic_sum (single_phase_graph_periodic q 0 v)
    (single_phase_graph_periodic q (0-π/2) w))

theorem actual_phase_pair_graph_vector {q : ℕ} {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w):
    diskEnergyVector (actual_phase_pair_graph_physical G K)=physicalPhasePairVector G K := by
  change diskEnergyVector (physical_graph_scale (1/π) (physical_graph_add (single_phase_graph_physical G 0) (single_phase_graph_physical K (0-π/2))))=_
  unfold physicalPhasePairVector normalizedPhysicalPhaseVector
  rw [disk_energy_vector_scale (1/π) (physical_graph_add (single_phase_graph_physical G 0) (single_phase_graph_physical K (0-π/2))),disk_energy_vector_add (single_phase_graph_physical G 0) (single_phase_graph_physical K (0-π/2)),smul_add]

def actualFinitePhaseReconstruction {ι : Type*} (g : ℝ→ℝ→ℝ) (s : Finset ι) (q : ι→ℕ)
    (v w : ι→ℝ→ℝ) (t φ : ℝ) :=
  g t φ+∑i∈s,physicalPhasePairGraph (q i) (v i) (w i) t φ

theorem actual_finite_phase_reconstruction {ι : Type*} {g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g) (s : Finset ι)
    (q : ι→ℕ) (F J v w : ι→ℝ→ℝ)
    (G : ∀i,MixedPhysicalModeResponse (q i) (F i) (v i))
    (K : ∀i,MixedPhysicalModeResponse (q i) (J i) (w i)):
    ∃R:PhysicalFiniteGraph (actualFinitePhaseReconstruction g s q v w),
      CirclePeriodicGraph (actualFinitePhaseReconstruction g s q v w) ∧
      diskEnergyVector R=diskEnergyVector H+∑i∈s,physicalPhasePairVector (G i) (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have E:actualFinitePhaseReconstruction g ∅ q v w=g:=by funext t φ;simp [actualFinitePhaseReconstruction]
    rw [E]
    exact ⟨H,P,by simp⟩
  | @insert i s I IH =>
    obtain ⟨R,P0,E⟩:=IH
    have J0:actualFinitePhaseReconstruction g (insert i s) q v w=
        sumPhysicalGraph (physicalPhasePairGraph (q i) (v i) (w i)) (actualFinitePhaseReconstruction g s q v w):=by
      funext t φ
      unfold actualFinitePhaseReconstruction sumPhysicalGraph
      rw [Finset.sum_insert I]
      ring
    rw [J0]
    refine ⟨physical_graph_add (actual_phase_pair_graph_physical (G i) (K i)) R,
      circle_periodic_sum (actual_phase_pair_graph_periodic _ _ _) P0,?_⟩
    rw [disk_energy_vector_add (actual_phase_pair_graph_physical (G i) (K i)) R,actual_phase_pair_graph_vector (G i) (K i),E,Finset.sum_insert I]
    abel

#print axioms actual_finite_phase_reconstruction
end AdS4CFT3.DiskQES.Angular
