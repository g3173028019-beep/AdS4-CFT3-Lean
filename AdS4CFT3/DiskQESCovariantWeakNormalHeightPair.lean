import AdS4CFT3.DiskQESCovariantRadialActualWeakJacobiHessian

/-! # Actual complete two-height reconstruction

Both physical weak normal heights are reconstructed from
their weighted gradients, not adjoined as independent
variables. Their paired measured L² height map is a linear
contraction. This is the correct input space for a supplied
mixed two-normal state entropy Hessian.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def weakNormalHeightPairLinear {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h):
    WeakNormalHilbert H P→ₗ[ℝ] DiskEnergyHilbert where
  toFun u:=WithLp.toLp 2 (fun i:Fin 2=>periodicHeightOperator H P (u i))
  map_add' u v:=by
    apply PiLp.ext
    intro i
    change periodicHeightOperator H P ((u+v) i)=periodicHeightOperator H P (u i)+periodicHeightOperator H P (v i)
    rw [PiLp.add_apply,map_add]
  map_smul' c u:=by
    apply PiLp.ext
    intro i
    change periodicHeightOperator H P ((c • u) i)=c • periodicHeightOperator H P (u i)
    rw [PiLp.smul_apply,map_smul]

theorem weak_normal_height_pair_norm_sq {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):‖weakNormalHeightPairLinear H P u‖^2≤‖u‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  change ‖periodicHeightOperator H P (u i)‖^2≤‖u i‖^2
  exact pow_le_pow_left₀ (norm_nonneg _) (periodic_height_operator_norm_bound H P (u i)) 2

theorem weak_normal_height_pair_norm {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):‖weakNormalHeightPairLinear H P u‖≤‖u‖:=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (weak_normal_height_pair_norm_sq H P u)

def weakNormalHeightPair {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h):
    WeakNormalHilbert H P→L[ℝ] DiskEnergyHilbert :=
  (weakNormalHeightPairLinear H P).mkContinuous 1
    (fun u=>by simpa only [one_mul] using weak_normal_height_pair_norm H P u)

theorem weak_normal_height_pair_components {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P) (i:Fin 2):
    weakNormalHeightPair H P u i=periodicHeightOperator H P (u i):=rfl

theorem weak_normal_height_pair_bound {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):‖weakNormalHeightPair H P u‖≤‖u‖:=
  weak_normal_height_pair_norm H P u

def SmallActualCovariantRadialSolution.normalHeightPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):SmallRadialWeakNormal S→L[ℝ] DiskEnergyHilbert :=
  weakNormalHeightPair S.finite_graphs.1 S.finite_graphs.2.2.1

theorem SmallActualCovariantRadialSolution.normal_height_pair_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S):‖S.normalHeightPair u‖≤‖u‖:=
  weak_normal_height_pair_bound S.finite_graphs.1 S.finite_graphs.2.2.1 u

theorem SmallActualCovariantRadialSolution.normal_height_pair_component {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2):
    S.normalHeightPair u i=periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (u i):=rfl

#print axioms SmallActualCovariantRadialSolution.normal_height_pair_bound
end AdS4CFT3.DiskQES.Covariant
