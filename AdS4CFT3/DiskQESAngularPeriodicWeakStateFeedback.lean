import AdS4CFT3.DiskQESAngularPeriodicWeakHeightOperator

/-!
# Full periodic weak QES response to bounded state Hessian and third variation

Treat the supplied state entropy Hessian as a bounded
self-adjoint operator on the true reconstructed height L²
space. For its third variation use a bounded bilinear
height-to-force map, representing the third entropy
derivative through the height pairing. Pull these forces
back by the adjoint of the true height reconstruction.
The actual complete periodic Hilbert space then gives the
unique second- and third-order weak response, including
the already derived geometric cubic current. This is not
a claim that arbitrary bulk state entropy has bounded L²
derivatives; these are explicit standard input hypotheses.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

abbrev DiskStateHessian := DiskGradientL2 →L[ℝ] DiskGradientL2
abbrev DiskStateThirdForce := DiskGradientL2 →L[ℝ] DiskGradientL2 →L[ℝ] DiskGradientL2

def periodicStateHessian {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian):periodicPhysicalClosure H P →L[ℝ] periodicPhysicalClosure H P :=
  (ContinuousLinearMap.adjoint (periodicHeightOperator H P)).comp (K.comp (periodicHeightOperator H P))

theorem periodic_state_hessian_pair {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian) (u v : periodicPhysicalClosure H P):
    inner ℝ (periodicStateHessian H P K u) v=
      inner ℝ (K (periodicHeightOperator H P u)) (periodicHeightOperator H P v) :=
  periodic_height_force_pair H P (K (periodicHeightOperator H P u)) v

theorem periodic_state_hessian_symmetric {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian) (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y))
    (u v : periodicPhysicalClosure H P):
    inner ℝ (periodicStateHessian H P K u) v=inner ℝ u (periodicStateHessian H P K v) := by
  rw [periodic_state_hessian_pair,S,real_inner_comm (periodicStateHessian H P K v) u,periodic_state_hessian_pair]
  exact real_inner_comm (K (periodicHeightOperator H P v)) (periodicHeightOperator H P u)

theorem periodic_state_hessian_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian) (u : periodicPhysicalClosure H P):
    ‖periodicStateHessian H P K u‖≤‖K‖*‖u‖ := by
  calc
    _≤‖K (periodicHeightOperator H P u)‖:=periodic_height_force_energy_bound H P _
    _≤‖K‖*‖periodicHeightOperator H P u‖:=K.le_opNorm _
    _≤_:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P u) (norm_nonneg _)

def periodicLeadingVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    periodicPhysicalClosure H P :=⟨diskEnergyVector H,periodic_gradient_mem H P H P⟩

def periodicStateSecondCorrection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian):periodicPhysicalClosure H P :=
  -periodicStateHessian H P K (periodicLeadingVector H P)

def periodicGeometricThirdCorrection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    periodicPhysicalClosure H P :=
  ⟨periodicCubicWeakCorrection H P B0 D,(periodicPhysicalClosure H P).starProjection_apply_mem _⟩

def periodicStateThirdCorrection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce):periodicPhysicalClosure H P :=
  periodicGeometricThirdCorrection H P B0 D-periodicStateHessian H P K (periodicStateSecondCorrection H P K)-
    (1/2:ℝ) • periodicHeightForce H P (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H))

theorem periodic_state_second_weak_equation {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian) (v : periodicPhysicalClosure H P):
    inner ℝ (periodicStateSecondCorrection H P K) v+
      inner ℝ (K (diskPhysicalHeightL2 H)) (periodicHeightOperator H P v)=0 := by
  unfold periodicStateSecondCorrection
  rw [inner_neg_left,periodic_state_hessian_pair]
  rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H from periodic_height_operator_actual H P H P]
  exact neg_add_cancel _

theorem periodic_state_third_weak_equation {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce) (v : periodicPhysicalClosure H P):
    inner ℝ (periodicStateThirdCorrection H P B0 D K T) v+
      inner ℝ (K (periodicHeightOperator H P (periodicStateSecondCorrection H P K))) (periodicHeightOperator H P v)+
      (1/2:ℝ)*inner ℝ (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H)) (periodicHeightOperator H P v)=
      inner ℝ (periodicGeometricThirdCorrection H P B0 D) v := by
  unfold periodicStateThirdCorrection
  have L:=real_inner_smul_left (periodicHeightForce H P (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H))) v (1/2)
  rw [inner_sub_left,inner_sub_left,L,periodic_state_hessian_pair,periodic_height_force_pair]
  ring

theorem periodic_state_third_physical_test_equation {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce):
    let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
    inner ℝ (periodicStateThirdCorrection H P B0 D K T) v+
      inner ℝ (K (periodicHeightOperator H P (periodicStateSecondCorrection H P K))) (diskPhysicalHeightL2 G)+
      (1/2:ℝ)*inner ℝ (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H)) (diskPhysicalHeightL2 G)=
      cubicGraphWeakWork h g := by
  dsimp only
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
  have E:=periodic_state_third_weak_equation H P B0 D K T v
  rw [periodic_height_operator_actual H P G Q] at E
  have L:inner ℝ (periodicGeometricThirdCorrection H P B0 D) v=cubicGraphWeakWork h g:=by
    change inner ℝ (periodicCubicWeakCorrection H P B0 D) (diskEnergyVector G)=_
    rw [periodic_cubic_weak_equation_on_closure H P B0 D (periodic_gradient_mem H P G Q),
      cubic_energy_source_pair_exact H G B0 D]
  rwa [L] at E

theorem periodic_state_second_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian) (u : periodicPhysicalClosure H P)
    (E : ∀v : periodicPhysicalClosure H P,inner ℝ u v+
      inner ℝ (K (diskPhysicalHeightL2 H)) (periodicHeightOperator H P v)=0):
    u=periodicStateSecondCorrection H P K := by
  let w:=u-periodicStateSecondCorrection H P K
  have L:inner ℝ w w=0:=by
    unfold w
    rw [inner_sub_left]
    linarith only [E w,periodic_state_second_weak_equation H P K w]
  have A:‖w‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at L
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [A,sq_nonneg ‖w‖]))

#print axioms periodic_state_hessian_energy_bound
#print axioms periodic_state_third_physical_test_equation
#print axioms periodic_state_second_unique
end AdS4CFT3.DiskQES.Angular
