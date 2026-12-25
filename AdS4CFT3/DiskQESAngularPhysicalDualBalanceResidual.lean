import AdS4CFT3.DiskQESAngularRegularizedPrimalStationarity

/-!
# Actual physical divergence balance residual of a measured dual current
A weighted current's complete weak divergence mismatch
is its orthogonal physical gradient projection plus
ε times the true adjoint height force. Its inner
product gives the precise all-periodic-test balance,
and residual zero is equivalent to affine dual
feasibility for an admissible current. The
regularized primal's genuine normalized current
has residual −λu exactly.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalDualProjection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (j : DiskEnergyHilbert):periodicPhysicalClosure H P:=
  ⟨(periodicPhysicalClosure H P).starProjection j,(periodicPhysicalClosure H P).starProjection_apply_mem j⟩

def physicalDualBalanceResidual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert):periodicPhysicalClosure H P:=
  physicalDualProjection H P j+eps • periodicHeightForce H P F

theorem actual_physical_dual_projection_pair {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (j : DiskEnergyHilbert) (u : periodicPhysicalClosure H P):
    inner ℝ (physicalDualProjection H P j) u=inner ℝ j u.1 := by
  unfold physicalDualProjection
  change inner ℝ ((periodicPhysicalClosure H P).starProjection j) u.1=_
  rw [(periodicPhysicalClosure H P).inner_starProjection_left_eq_right,
    (periodicPhysicalClosure H P).starProjection_eq_self_iff.mpr u.2]

theorem actual_physical_dual_balance_pair {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert) (u : periodicPhysicalClosure H P):
    inner ℝ (physicalDualBalanceResidual H P F eps j) u=
      inner ℝ j u.1+eps*inner ℝ F (periodicHeightOperator H P u) := by
  unfold physicalDualBalanceResidual
  rw [inner_add_left,real_inner_smul_left (periodicHeightForce H P F) u eps,
    actual_physical_dual_projection_pair,periodic_height_force_pair]

theorem actual_physical_dual_certificate_iff_balance_zero {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert):
    PhysicalAffineQESDualCertificate H P F eps j↔PhysicalDualCurrentAdmissible j ∧
      physicalDualBalanceResidual H P F eps j=0 := by
  constructor
  · intro J
    refine ⟨J.1,?_⟩
    let r:=physicalDualBalanceResidual H P F eps j
    have A:inner ℝ r r=0:=(actual_physical_dual_balance_pair H P F eps j r).trans (J.2 r)
    rw [real_inner_self_eq_norm_sq] at A
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)
  · rintro ⟨J,B⟩
    refine ⟨J,?_⟩
    intro u
    rw [←actual_physical_dual_balance_pair H P F eps j u,B,inner_zero_left]

theorem actual_regularized_primal_dual_balance_defect {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (u : periodicPhysicalClosure H P)
    (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    physicalDualBalanceResidual H P F eps (exactWeakAreaForceVector u.1)=-(l • u) := by
  have A:physicalDualBalanceResidual H P F eps (exactWeakAreaForceVector u.1)+l • u=0:=U
  exact eq_neg_of_add_eq_zero_left A

theorem actual_physical_dual_balance_continuous {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    Continuous (physicalDualBalanceResidual H P F eps) := by
  have C:Continuous (physicalDualProjection H P):=by
    apply Continuous.subtype_mk
    exact (periodicPhysicalClosure H P).starProjection.continuous
  exact C.add continuous_const

#print axioms actual_physical_dual_certificate_iff_balance_zero
#print axioms actual_regularized_primal_dual_balance_defect
end AdS4CFT3.DiskQES.Angular
