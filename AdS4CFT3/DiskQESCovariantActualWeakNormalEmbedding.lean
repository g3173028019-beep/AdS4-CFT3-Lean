import AdS4CFT3.DiskQESCovariantRadialWeakJacobiMatrix
import AdS4CFT3.DiskQESCovariantRadialSmallCompactHessian

/-! # Actual physical normal tests in the complete Jacobi space

The five component projections have literal L² representatives
for actual finite-energy periodic normal tests. In particular,
the height is the previously reconstructed physical height,
not a free auxiliary component, and the normalized gradient
scaling reverses exactly on the physical open chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def actualWeakNormalPair {h g k:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (G:PhysicalFiniteGraph g) (Q:CirclePeriodicGraph g) (K:PhysicalFiniteGraph k) (R:CirclePeriodicGraph k):
    WeakNormalHilbert H P :=
  WithLp.toLp 2 ![⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩,
    ⟨diskEnergyVector K,periodic_gradient_mem H P K R⟩]

def actualScaledNormalJet (g k:ℝ→ℝ→ℝ) (x:ℝ×ℝ):ScaledNormalJet :=
  ![measuredGraphHeight g x,physicalWeightedR g x,physicalWeightedA g x,
    physicalWeightedR k x,physicalWeightedA k x]

theorem actual_weak_normal_pair_components {h g k:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (G:PhysicalFiniteGraph g) (Q:CirclePeriodicGraph g) (K:PhysicalFiniteGraph k) (R:CirclePeriodicGraph k):
    ∀ᵐx ∂diskMeasure,weakNormalPointJet H P (actualWeakNormalPair H P G Q K R) x=actualScaledNormalJet g k x := by
  let u:=actualWeakNormalPair H P G Q K R
  have U0:weakNormalComponent H P 0 u=diskPhysicalHeightL2 G:=by
    rw [weak_normal_component_zero]
    exact periodic_height_operator_actual H P G Q
  have U1:weakNormalComponent H P 1 u=(physical_weighted_R_memLp G).toLp (physicalWeightedR g):=by rfl
  have U2:weakNormalComponent H P 2 u=(physical_weighted_A_memLp G).toLp (physicalWeightedA g):=by rfl
  have U3:weakNormalComponent H P 3 u=(physical_weighted_R_memLp K).toLp (physicalWeightedR k):=by rfl
  have U4:weakNormalComponent H P 4 u=(physical_weighted_A_memLp K).toLp (physicalWeightedA k):=by rfl
  filter_upwards [(physical_graph_height_memLp G).coeFn_toLp,
    (physical_weighted_R_memLp G).coeFn_toLp,(physical_weighted_A_memLp G).coeFn_toLp,
    (physical_weighted_R_memLp K).coeFn_toLp,(physical_weighted_A_memLp K).coeFn_toLp] with x E0 E1 E2 E3 E4
  change weakNormalPointJet H P u x=actualScaledNormalJet g k x
  funext i
  fin_cases i
  · change weakNormalComponent H P 0 u x=measuredGraphHeight g x
    rw [U0]
    exact E0
  · change weakNormalComponent H P 1 u x=physicalWeightedR g x
    rw [U1];exact E1
  · change weakNormalComponent H P 2 u x=physicalWeightedA g x
    rw [U2];exact E2
  · change weakNormalComponent H P 3 u x=physicalWeightedR k x
    rw [U3];exact E3
  · change weakNormalComponent H P 4 u x=physicalWeightedA k x
    rw [U4];exact E4

theorem actual_scaled_radial_inverse (g:ℝ→ℝ→ℝ) {x:ℝ×ℝ} (X:x.1∈Ioo (0:ℝ) 1):
    scaledPhysicalRadial x.1 (physicalWeightedR g x)=measuredGraphR g x:=by
  have T:x.1≠0:=X.1.ne'
  have A:=ang_pos X
  unfold scaledPhysicalRadial physicalWeightedR radialWeight
  rw [sqrt_div A.le,sqrt_sq X.1.le]
  field_simp [T,(sqrt_pos.mpr A).ne']

theorem actual_scaled_angular_inverse (g:ℝ→ℝ→ℝ) {x:ℝ×ℝ} (X:x.1∈Ioo (0:ℝ) 1):
    scaledPhysicalAngular x.1 (physicalWeightedA g x)=measuredGraphA g x:=by
  have T:x.1≠0:=X.1.ne'
  have A:=ang_pos X
  unfold scaledPhysicalAngular physicalWeightedA angularWeight
  rw [sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one,sqrt_mul (sq_nonneg x.1),sqrt_sq X.1.le]
  field_simp [T,(sqrt_pos.mpr A).ne']

theorem actual_scaled_normal_hessian_density {g k : ℝ→ℝ→ℝ} {x:ℝ×ℝ}
    (X:x.1∈Ioo (0:ℝ) 1) (h p a : ℝ):
    radialScaledHessianPair x.1 h p a (actualScaledNormalJet g k x) (actualScaledNormalJet g k x)=
      covariantNormalSecondVariationDensity x.1 h p 0 a 0 (measuredGraphHeight g x)
        (measuredGraphR g x) (measuredGraphA g x) (measuredGraphR k x) (measuredGraphA k x):=by
  rw [←radial_scaled_hessian_exact X]
  change covariantNormalSecondVariationDensity x.1 h p 0 a 0 (measuredGraphHeight g x)
    (scaledPhysicalRadial x.1 (physicalWeightedR g x)) (scaledPhysicalAngular x.1 (physicalWeightedA g x))
    (scaledPhysicalRadial x.1 (physicalWeightedR k x)) (scaledPhysicalAngular x.1 (physicalWeightedA k x))=_
  rw [actual_scaled_radial_inverse g X,actual_scaled_angular_inverse g X,
    actual_scaled_radial_inverse k X,actual_scaled_angular_inverse k X]

#print axioms actual_weak_normal_pair_components
#print axioms actual_scaled_normal_hessian_density
end AdS4CFT3.DiskQES.Covariant
