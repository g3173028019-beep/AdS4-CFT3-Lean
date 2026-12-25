import AdS4CFT3.DiskQESAngularOrthogonalPhaseEnergy
import AdS4CFT3.DiskQESAngularPeriodicWeakEnergyCorrection

/-!
# A genuine single real phase mode as an actual physical graph
The verified phase-finite graph contract specializes to one
actual classical physical mode, with literal radial and angle
derivatives, endpoint cubic trace and true physical energy.
The exact measured norm is π times the radial modal
energy at positive frequency. This supplies actual physical
gradient vectors for reconstructing the completed correction;
the normalization will be supplied by the measured moments.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def singlePhaseModeGraph (q : ℕ) (β : ℝ) (v : ℝ→ℝ) (t φ : ℝ) :=
  v t*cos ((q:ℝ)*φ+β)

theorem single_phase_graph_physical {q : ℕ} {F v : ℝ→ℝ} (V : MixedPhysicalModeResponse q F v) (β : ℝ):
    PhysicalFiniteGraph (singlePhaseModeGraph q β v) := by
  have E:=phase_finite_physical_graph ({()}:Finset Unit) (fun _=>q) (fun _=>β)
    (fun _=>F) (fun _=>v) (fun i I=>V)
  have Z : phaseFiniteGraph ({()}:Finset Unit) (fun _=>q) (fun _=>β) (fun _=>v)=singlePhaseModeGraph q β v := by
    funext t φ
    simp [phaseFiniteGraph,singlePhaseModeGraph]
  rw [Z] at E
  simpa using E

theorem single_phase_graph_periodic (q : ℕ) (β : ℝ) (v : ℝ→ℝ):
    CirclePeriodicGraph (singlePhaseModeGraph q β v) := by
  intro t φ
  unfold singlePhaseModeGraph
  rw [show (q:ℝ)*(φ+2*π)+β=(q:ℝ)*φ+β+(q:ℝ)*(2*π) by ring,cos_add_nat_mul_two_pi]

theorem single_phase_graph_actual_radial {q : ℕ} {F v : ℝ→ℝ} (V : MixedPhysicalModeResponse q F v)
    (β : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (singlePhaseModeGraph q β v) t φ=deriv v t*cos ((q:ℝ)*φ+β) :=
  ((V.equation.jets t T).1.hasDerivAt.mul_const _).deriv

theorem single_phase_graph_actual_angle (q : ℕ) (β : ℝ) (v : ℝ→ℝ) (t φ : ℝ):
    graphAngular (singlePhaseModeGraph q β v) t φ=-(q:ℝ)*v t*sin ((q:ℝ)*φ+β) := by
  have D:HasDerivAt (singlePhaseModeGraph q β v t) (-(q:ℝ)*v t*sin ((q:ℝ)*φ+β)) φ:=by
    unfold singlePhaseModeGraph
    apply ((((hasDerivAt_id' φ).const_mul (q:ℝ)).add_const β).cos.const_mul (v t)).congr_deriv
    ring
  exact D.deriv

theorem single_positive_phase_graph_energy {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (V : MixedPhysicalModeResponse q F v) (β : ℝ):
    graphQuadValue (singlePhaseModeGraph q β v)=π/2*actualModeEnergy q v := by
  have E:=phase_finite_orthogonal_energy ({()}:Finset Unit) (fun _=>q) (fun _=>β) (fun _=>F) (fun _=>v)
    (fun i I=>Q) (by intro i j N; exact False.elim (N (Subsingleton.elim _ _))) (fun i I=>V)
  have Z : phaseFiniteGraph ({()}:Finset Unit) (fun _=>q) (fun _=>β) (fun _=>v)=singlePhaseModeGraph q β v := by
    funext t φ
    simp [phaseFiniteGraph,singlePhaseModeGraph]
  rw [Z] at E
  simpa using E

theorem single_positive_phase_graph_gradient_norm {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (V : MixedPhysicalModeResponse q F v) (β : ℝ):
    ‖diskEnergyVector (single_phase_graph_physical V β)‖^2=π*actualModeEnergy q v := by
  rw [disk_energy_norm_exact,single_positive_phase_graph_energy Q V β]
  ring

#print axioms single_positive_phase_graph_gradient_norm
end AdS4CFT3.DiskQES.Angular
