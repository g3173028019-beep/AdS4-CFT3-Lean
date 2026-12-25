import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedback

/-!
# Uniqueness and energy bounds for the full weak state corrections

On the complete periodic gradient Hilbert space, a second
or third correction satisfying the corresponding weak
Jacobi equation is unique. The true reconstructed-height
contraction bounds the state Hessian and third variation,
so the correcting energy depends only on the leading
energy, the explicit finite cubic geometric source and the
supplied bounded state operators. This is a controlled
state-feedback expansion, not an unrestricted existence
statement for arbitrary nonperturbative QES.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_state_third_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce) (u : periodicPhysicalClosure H P)
    (E : ∀v : periodicPhysicalClosure H P,inner ℝ u v+
      inner ℝ (K (periodicHeightOperator H P (periodicStateSecondCorrection H P K))) (periodicHeightOperator H P v)+
      (1/2:ℝ)*inner ℝ (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H)) (periodicHeightOperator H P v)=
      inner ℝ (periodicGeometricThirdCorrection H P B0 D) v):
    u=periodicStateThirdCorrection H P B0 D K T := by
  let w:=u-periodicStateThirdCorrection H P B0 D K T
  have Q:inner ℝ w w=0:=by
    change inner ℝ (u-periodicStateThirdCorrection H P B0 D K T) w=0
    rw [inner_sub_left]
    linarith only [E w,periodic_state_third_weak_equation H P B0 D K T w]
  have A:‖w‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at Q
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [A,sq_nonneg ‖w‖]))

theorem periodic_state_second_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (K : DiskStateHessian):
    ‖periodicStateSecondCorrection H P K‖≤‖K‖*‖diskEnergyVector H‖ := by
  unfold periodicStateSecondCorrection
  rw [norm_neg]
  exact periodic_state_hessian_energy_bound H P K (periodicLeadingVector H P)

theorem periodic_geometric_third_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    ‖periodicGeometricThirdCorrection H P B0 D‖≤B*‖diskEnergyVector H‖ := by
  have L:‖periodicCubicWeakCorrection H P B0 D‖≤‖cubicEnergySourceVector H B0 D‖:=
    (periodicPhysicalClosure H P).norm_starProjection_apply_le _
  have E:=cubic_source_vector_norm_bound H B0 D
  have W:‖cubicEnergySourceVector H B0 D‖≤B*‖diskEnergyVector H‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg B0 (norm_nonneg _))).mp
    rw [mul_pow]
    exact E
  exact L.trans W

theorem periodic_state_third_force_bound (T : DiskStateThirdForce) (x : DiskGradientL2):
    ‖T x x‖≤‖T‖*‖x‖^2 := by
  calc
    _≤‖T x‖*‖x‖:=(T x).le_opNorm x
    _≤(‖T‖*‖x‖)*‖x‖:=mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
    _=_:=by ring

theorem periodic_state_third_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce):
    ‖periodicStateThirdCorrection H P B0 D K T‖≤
      (B+‖K‖^2)*‖diskEnergyVector H‖+‖T‖*‖diskEnergyVector H‖^2/2 := by
  let z:=diskPhysicalHeightL2 H
  let u:=periodicStateSecondCorrection H P K
  let g:=periodicGeometricThirdCorrection H P B0 D
  let a:=periodicStateHessian H P K u
  let b:=(1/2:ℝ) • periodicHeightForce H P (T z z)
  have G:=periodic_geometric_third_energy_bound H P B0 D
  have A:‖a‖≤‖K‖*(‖K‖*‖diskEnergyVector H‖):=
    (periodic_state_hessian_energy_bound H P K u).trans
      (mul_le_mul_of_nonneg_left (periodic_state_second_energy_bound H P K) (norm_nonneg _))
  have B1:‖b‖≤‖T‖*‖z‖^2/2:=by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
    have L:‖periodicHeightForce H P (T z z)‖≤‖T‖*‖z‖^2:=
      (periodic_height_force_energy_bound H P _).trans (periodic_state_third_force_bound T z)
    linarith only [L]
  have Z:‖z‖^2≤‖diskEnergyVector H‖^2:=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (actual_physical_height_norm_bound H)
  have B2:‖b‖≤‖T‖*‖diskEnergyVector H‖^2/2:=B1.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Z (norm_nonneg T)) (by norm_num))
  change ‖g-a-b‖≤_
  have L:‖g-a-b‖≤‖g‖+‖a‖+‖b‖:=
    (norm_sub_le (g-a) b).trans (add_le_add (norm_sub_le g a) (le_refl ‖b‖))
  nlinarith only [L,G,A,B2]

#print axioms periodic_state_third_unique
#print axioms periodic_state_third_energy_bound
end AdS4CFT3.DiskQES.Angular
