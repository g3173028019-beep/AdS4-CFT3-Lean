import AdS4CFT3.DiskQESAngularPhysicalReferenceIndependence
import AdS4CFT3.DiskQESAngularStateResponseLipschitz

/-!
# Actual nonuniform leading-state solution stability across reference geometries
The newly proved reference independence allows two leading
physical disk graphs satisfying the true periodic Jacobi
equation to be compared in their common actual completed
space. Their difference is exactly the physical adjoint
response to the difference of their actual affine sources.
This yields real energy, L² height and weighted UV bounds
even when the leading geometries and Fourier data differ.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_leading_physical_source_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2)
    (A : periodicLeadingVector H P= -periodicHeightForce H P F)
    (B : periodicLeadingVector G Q= -periodicHeightForce G Q J):
    ‖diskEnergyVector H-diskEnergyVector G‖≤‖F-J‖ ∧
    ‖diskPhysicalHeightL2 H-diskPhysicalHeightL2 G‖≤‖F-J‖ ∧
    ∃w:ℝ×ℝ→ℝ,Measurable w ∧
      w=ᵐ[diskMeasure] (diskPhysicalHeightL2 H-diskPhysicalHeightL2 G:DiskGradientL2) ∧
      ∀t∈Icc (0:ℝ) 1,∀φ,|w (t,φ)|≤stateResponseTraceConstant*‖F-J‖*t*sqrt t := by
  let u:=periodicLeadingVector H P
  let v:=periodicPhysicalReferenceTransport G Q H P (periodicLeadingVector G Q)
  have D:u-v=periodicHeightForce H P (J-F):=by
    unfold u v
    rw [A,B,periodic_reference_transport_neg,periodic_force_reference_independent,periodic_height_force_sub]
    abel
  have X:=periodic_height_force_energy_bound H P (J-F)
  rw [←D,norm_sub_rev J F] at X
  have Y:periodicHeightOperator H P u=diskPhysicalHeightL2 H:=periodic_height_operator_actual H P H P
  have Z:periodicHeightOperator H P v=diskPhysicalHeightL2 G:=by
    unfold v
    rw [periodic_height_reference_independent G Q H P]
    exact periodic_height_operator_actual G Q G Q
  have E:‖diskPhysicalHeightL2 H-diskPhysicalHeightL2 G‖≤‖F-J‖:=by
    rw [←Y,←Z,←map_sub]
    exact (periodic_height_operator_norm_bound H P (u-v)).trans X
  refine ⟨X,E,?_⟩
  obtain ⟨w,M,W,TB⟩:=actual_periodic_state_height_norm_trace H P (J-F)
  rw [←D,map_sub,Y,Z] at W
  rw [norm_sub_rev J F] at TB
  exact ⟨w,M,W,TB⟩

theorem actual_infinite_leading_source_family_lipschitz {n m : ℕ→ℕ} {j k : ℕ→ℝ→ℝ}
    {a b c C a' b' c' C' : ℝ} {M N : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (E : CommonSupportFourierData m k a' b' c' C' N)
    (α β : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (Q : OrthogonalPhaseFamily m β):
    let H:=infinite_closed_graph_physical D.smooth α O
    let G:=infinite_closed_graph_physical E.smooth β Q
    let F:=infiniteForceL2 D.smooth α
    let J:=infiniteForceL2 E.smooth β
    ‖diskEnergyVector H-diskEnergyVector G‖≤‖F-J‖ ∧
    ‖diskPhysicalHeightL2 H-diskPhysicalHeightL2 G‖≤‖F-J‖ ∧
    ∃w:ℝ×ℝ→ℝ,Measurable w ∧
      w=ᵐ[diskMeasure] (diskPhysicalHeightL2 H-diskPhysicalHeightL2 G:DiskGradientL2) ∧
      ∀t∈Icc (0:ℝ) 1,∀φ,|w (t,φ)|≤stateResponseTraceConstant*‖F-J‖*t*sqrt t := by
  dsimp only
  let H:=infinite_closed_graph_physical D.smooth α O
  let G:=infinite_closed_graph_physical E.smooth β Q
  let P:=infinite_closed_graph_circle_periodic n α j
  let R:=infinite_closed_graph_circle_periodic m β k
  exact actual_leading_physical_source_lipschitz H P G R
    (infiniteForceL2 D.smooth α) (infiniteForceL2 E.smooth β)
    (periodic_leading_response_height_force D α O) (periodic_leading_response_height_force E β Q)

#print axioms actual_leading_physical_source_lipschitz
#print axioms actual_infinite_leading_source_family_lipschitz
end AdS4CFT3.DiskQES.Angular
