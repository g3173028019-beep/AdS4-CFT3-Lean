import AdS4CFT3.DiskQESAngularGalerkinAreaLocalBound
import AdS4CFT3.DiskQESAngularExactConvexStateGlobalMinimum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact nonlinear QES Galerkin existence for nonradial trial spaces
On a finite-dimensional actual physical periodic trial
space W, take a positive radius r such that its norm ball
has actual scaled slopes t²|u|²≤1 almost everywhere.
For a supplied continuous convex physical state entropy
with actual directional force Ψ, ε‖Ψ(0)‖<r/3 puts every
boundary trial above the vacuum trial. Compactness of the
finite-dimensional ball gives an interior minimizer and
the exact nonlinear Galerkin QES residual vanishes against
all W directions. This concerns actual nonpolynomial
area and actual state entropy, not a polynomial
approximation. Uniform bounds as W grows and full-space
nonradial existence are separate questions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def PhysicalGalerkinScaledSlopeBall {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : Submodule ℝ (periodicPhysicalClosure H P)) (r : ℝ):Prop :=
  ∀u:W,‖u‖≤r → ∀ᵐx ∂diskMeasure,x.1^2*((u.1.1 0 x)^2+(u.1.1 1 x)^2)≤1

theorem actual_galerkin_entropy_vacuum_lower {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (Q : DiskGradientL2→ℝ)
    (C : ConvexOn ℝ univ Q) (Ψ : DiskGradientL2→DiskGradientL2)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    (u : periodicPhysicalClosure H P) {eps : ℝ} (E : 0<eps)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1):
    Q 0+‖u‖^2/(3*eps)-‖Ψ 0‖*‖u‖≤actualExactWeakGeneralizedEntropy H P Q u eps := by
  let z:=periodicHeightOperator H P u
  have A:=actual_weak_area_local_scaled_slope_lower u.1 B
  have A0:=div_le_div_of_nonneg_right A E.le
  have L:=actual_convex_state_directional_support Q C Ψ D 0 z
  rw [sub_zero] at L
  have T:=abs_real_inner_le_norm (Ψ 0) z
  have T0:-(‖Ψ 0‖*‖z‖) ≤ inner ℝ (Ψ 0) z:=(abs_le.mp T).1
  have N:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P u) (norm_nonneg (Ψ 0))
  unfold actualExactWeakGeneralizedEntropy
  change _≤weakPhysicalAreaDefect u.1/eps+Q z
  change ‖u‖^2/3/eps≤weakPhysicalAreaDefect u.1/eps at A0
  rw [div_div] at A0
  linarith only [A0,L,T0,N]

theorem actual_exact_galerkin_qes_exists {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : Submodule ℝ (periodicPhysicalClosure H P)) [FiniteDimensional ℝ W]
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps r : ℝ} (E : 0<eps) (R : 0<r) (B : PhysicalGalerkinScaledSlopeBall H P W r)
    (S : eps*‖Ψ 0‖<r/3):
    ∃u:W,‖u‖<r ∧
      (∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0) := by
  let f:=fun u:W=>actualExactWeakGeneralizedEntropy H P Q u.1 eps
  have A:Continuous (fun u:W=>weakPhysicalAreaDefect u.1.1):=
    weak_physical_area_continuity.comp (continuous_subtype_val.comp continuous_subtype_val)
  have D0:Continuous (fun u:W=>Q (periodicHeightOperator H P u.1)):=
    QC.comp ((periodicHeightOperator H P).continuous.comp continuous_subtype_val)
  have F:Continuous f:=(A.div_const eps).add D0
  have Z:(0:W)∈Metric.closedBall 0 r:=Metric.mem_closedBall_self R.le
  obtain ⟨u,U,M⟩:=(isCompact_closedBall (0:W) r).exists_isMinOn ⟨0,Z⟩ F.continuousOn
  have U0:‖u‖≤r:=by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero] at U
    exact U
  have E0:f 0=Q 0:=by
    unfold f actualExactWeakGeneralizedEntropy
    simp only [Submodule.coe_zero,weak_physical_area_zero,zero_div,map_zero,zero_add]
  have M0:f u≤Q 0:=(M Z).trans_eq E0
  have U1:‖u‖<r:=by
    by_contra K
    have L:‖u‖=r:=le_antisymm U0 (le_of_not_gt K)
    have B0:=actual_galerkin_entropy_vacuum_lower H P Q C Ψ D u.1 E (B u U0)
    change Q 0+‖u‖^2/(3*eps)-‖Ψ 0‖*‖u‖≤f u at B0
    rw [L] at B0
    have P0:‖Ψ 0‖<r/(3*eps):=by
      apply (lt_div_iff₀ (mul_pos (by norm_num) E)).mpr
      nlinarith only [S]
    have P1:=mul_pos (sub_pos.mpr P0) R
    have P2:r/(3*eps)*r=r^2/(3*eps):=by ring
    nlinarith only [B0,M0,P1,P2]
  refine ⟨u,U1,?_⟩
  intro v
  have L0:ContinuousAt (fun s:ℝ=>u+s • v) 0:=by fun_prop
  have U2:u∈Metric.ball (0:W) r:=by
    rw [Metric.mem_ball,dist_eq_norm,sub_zero]
    exact U1
  have L1:∀ᶠs:ℝ in 𝓝 0,u+s • v∈Metric.ball (0:W) r:=by
    have V:Metric.ball (0:W) r∈𝓝 (u+(0:ℝ) • v):=by simpa using Metric.isOpen_ball.mem_nhds U2
    exact L0.tendsto V
  have LM:IsLocalMin (fun s:ℝ=>f (u+s • v)) 0:=by
    filter_upwards [L1] with s Hs
    have Z0:=M (Metric.ball_subset_closedBall Hs)
    change f u≤f (u+s • v) at Z0
    simpa only [zero_smul,add_zero] using Z0
  have A0:=actual_exact_qes_first_variation H P Q u.1 v.1 _ (D _) eps
  have D1:deriv (fun s:ℝ=>f (u+s • v)) 0=0:=LM.deriv_eq_zero
  exact A0.deriv.symm.trans D1

#print axioms actual_exact_galerkin_qes_exists
end AdS4CFT3.DiskQES.Angular
