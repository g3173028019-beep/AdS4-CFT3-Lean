import AdS4CFT3.DiskQESAngularWeakPhaseModeProjection
import AdS4CFT3.DiskQESAngularPhysicalPhaseOrthogonality
import AdS4CFT3.DiskQESAngularWeakEnergyArea

/-!
# Normalized actual two-phase physical projection at each positive frequency
The cosine and sine moments use the angular normalization
1/π. Their true classical graph vectors therefore constitute
an orthogonal pair, orthogonal to every other frequency and
to the actual radial mean. Pairing with the measured weak
gradient reproduces their exact squared norm.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def normalizedPhysicalPhaseVector {q : ℕ} {F v : ℝ→ℝ} (G : MixedPhysicalModeResponse q F v) (β : ℝ) :=
  (1/π:ℝ) • diskEnergyVector (single_phase_graph_physical G β)

theorem normalized_physical_phase_norm {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (β : ℝ):
    ‖normalizedPhysicalPhaseVector G β‖^2=actualModeEnergy q v/π := by
  unfold normalizedPhysicalPhaseVector
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/π),mul_pow,single_positive_phase_graph_gradient_norm Q G β]
  field_simp [pi_ne_zero]

theorem normalized_phase_actual_projection {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) {q : ℕ} (Q : 0<q) {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (β : ℝ)
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q β)
    (D : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β):
    inner ℝ (normalizedPhysicalPhaseVector G β) u=‖normalizedPhysicalPhaseVector G β‖^2 := by
  rw [normalized_physical_phase_norm Q G β]
  unfold normalizedPhysicalPhaseVector
  rw [real_inner_smul_left,actual_weak_single_phase_pairing H P U G β V D]
  ring

theorem normalized_phase_actual_orthogonal {q k : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse k J w) (β γ : ℝ)
    (O : q≠k ∨ cos (β-γ)=0):
    inner ℝ (normalizedPhysicalPhaseVector G β) (normalizedPhysicalPhaseVector K γ)=0 := by
  unfold normalizedPhysicalPhaseVector
  rw [real_inner_smul_left,real_inner_smul_right,actual_single_phase_graph_orthogonal Q β γ G K O]
  ring

theorem normalized_phase_radial_orthogonal {q : ℕ} (Q : 0<q) {F v f : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (β : ℝ) (H : PhysicalFiniteGraph (fun t (_φ:ℝ)=>f t)):
    inner ℝ (normalizedPhysicalPhaseVector G β) (diskEnergyVector H)=0 := by
  unfold normalizedPhysicalPhaseVector
  rw [real_inner_smul_left,actual_single_phase_radial_graph_orthogonal Q β G H,mul_zero]

def physicalPhasePairVector {q : ℕ} {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w) :=
  normalizedPhysicalPhaseVector G 0+normalizedPhysicalPhaseVector K (0-π/2)

theorem actual_phase_pair_vector_norm {q : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w):
    ‖physicalPhasePairVector G K‖^2=(actualModeEnergy q v+actualModeEnergy q w)/π := by
  unfold physicalPhasePairVector
  rw [norm_add_sq_real,normalized_phase_actual_orthogonal Q G K 0 (0-π/2)
    (Or.inr (by simp [cos_pi_div_two])),normalized_physical_phase_norm Q G 0,
    normalized_physical_phase_norm Q K (0-π/2)]
  ring

theorem actual_phase_pair_distinct_orthogonal {q k : ℕ} (Q : 0<q) (N : q≠k)
    {F J v w F' J' v' w' : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v) (K : MixedPhysicalModeResponse q J w)
    (G' : MixedPhysicalModeResponse k F' v') (K' : MixedPhysicalModeResponse k J' w'):
    inner ℝ (physicalPhasePairVector G K) (physicalPhasePairVector G' K')=0 := by
  unfold physicalPhasePairVector
  simp only [inner_add_left,inner_add_right]
  rw [normalized_phase_actual_orthogonal Q G G' _ _ (Or.inl N),
    normalized_phase_actual_orthogonal Q G K' _ _ (Or.inl N),
    normalized_phase_actual_orthogonal Q K G' _ _ (Or.inl N),
    normalized_phase_actual_orthogonal Q K K' _ _ (Or.inl N)]
  ring

theorem actual_weak_jacobi_density_norm (u : DiskEnergyHilbert):
    (∫x,weakJacobiDensity u x ∂diskMeasure)=‖u‖^2/2 := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  have R:=actual_L2_inner_real (Lp.memLp (u 0)) (Lp.memLp (u 0))
  have A:=actual_L2_inner_real (Lp.memLp (u 1)) (Lp.memLp (u 1))
  rw [Lp.toLp_coeFn] at R A
  rw [R,A]
  unfold weakJacobiDensity
  rw [integral_div]
  have R0:Integrable (fun x=>(u 0 x)^2) diskMeasure:=(Lp.memLp (u 0)).integrable_sq
  have A0:Integrable (fun x=>(u 1 x)^2) diskMeasure:=(Lp.memLp (u 1)).integrable_sq
  rw [integral_add R0 A0]
  simp only [pow_two]

#print axioms normalized_phase_actual_projection
#print axioms actual_phase_pair_distinct_orthogonal
#print axioms actual_weak_jacobi_density_norm
end AdS4CFT3.DiskQES.Angular
