import AdS4CFT3.ThermalHairThermalJacobiReference
import AdS4CFT3.ThermalHairMorseIndex

/-!
# Strict radial static stability on the original ordered thermal branch

The operator uses C42's actual varying-radius solution. At its physical
boundary coupling κ=κc the sharp source-sector lower bound is of order
a² and is attained. Zero-source trials are not assigned a positive
uniform bound by this estimate: strict positivity for a nonzero trial
comes instead from rigidity of the ground-state transform.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qThermalHessianForm (μ κ g γ a α : ℝ) (u : ℝ → ℝ) :=
  qBFRadialForm μ κ α (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) u

/-- Sharp criterion for the form on these backgrounds at an arbitrary
trial Robin coupling κ: crossing the physical neutral slope produces
a negative direction and no negative direction occurs above it. -/
theorem actual_ordered_sharp_static_threshold {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](qTR g γ a)) → Tendsto hi l atTop → ∀ κ : ℝ,
      (∀ (u : ℝ → ℝ) (α β E : ℝ), QBFQuadraticTrial (qTR g γ a) μ u α β →
        Tendsto (fun i => qThermalHessianForm μ κ g γ a α u (lo i) (hi i)) l (𝓝 E) → 0≤E)
      ↔ qLevelRobin μ g γ a≤κ := by
  filter_upwards [actual_thermal_jacobi_reference U Y g] with a A
  intro ι l _ lo hi L H κ
  exact bf_nonnegative_form_iff_robin A L H

/-- For every nonzero sufficiently small ordered background at the
original physical mixed boundary and every finite exhaustion energy,
zero energy occurs exactly for the zero exterior trial. -/
theorem actual_ordered_hair_static_positive {μ g γ : ℝ} (U : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](qTR g γ a)) → Tendsto hi l atTop →
      ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial (qTR g γ a) μ u α β →
        Tendsto (fun i => qThermalHessianForm μ (qCritical μ) g γ a α u (lo i) (hi i)) l (𝓝 E) →
        0≤E ∧ (E=0 ↔ ∀ r, qTR g γ a<r → u r=0) := by
  filter_upwards [actual_thermal_jacobi_reference U Y.ne' g,fixed_boundary_above_transverse U G Y,
    eventually_nhdsWithin_of_eventually_nhds (qThermalHessian_principal_positive g γ)] with a A K F
  intro ι l _ lo hi L H u α β E T Q
  exact ⟨(bf_nonnegative_form_iff_robin A L H).2 K.le u α β E T Q,
    bf_supercritical_zero_iff A T (fun r h => (F r h).ne') K L H Q⟩

/-- The finite-source part of the bound is itself sharp at the
physical coupling and explicitly related to the transverse
susceptibility gap on the two-control chart. -/
theorem actual_ordered_sharp_source_cost {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](qTR g γ a)) → Tendsto hi l atTop →
      ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial (qTR g γ a) μ u α β →
        Tendsto (fun i => qThermalHessianForm μ (qCritical μ) g γ a α u (lo i) (hi i)) l (𝓝 E) →
        a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2))*α^2≤E := by
  filter_upwards [actual_thermal_jacobi_reference U Y g,fixed_boundary_transverse_gap U g γ] with a A C
  intro ι l _ lo hi L H u α β E T Q
  rw [←C]; exact bf_sharp_robin_lower_bound A T L H Q

/-- At the modified coupling equal to the measured zero-mode slope
the complete radial nullspace is one-dimensional on the exterior. -/
theorem actual_ordered_threshold_kernel {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](qTR g γ a)) → Tendsto hi l atTop →
      ∀ {u : ℝ → ℝ} {α β E : ℝ}, QBFQuadraticTrial (qTR g γ a) μ u α β →
        Tendsto (fun i => qThermalHessianForm μ (qLevelRobin μ g γ a) g γ a α u (lo i) (hi i)) l (𝓝 E) →
        (E=0 ↔ ∃ c : ℝ, ∀ r, qTR g γ a<r → u r=c*qThermalNeutral g γ a r) := by
  filter_upwards [actual_thermal_jacobi_reference U Y g,
    eventually_nhdsWithin_of_eventually_nhds (qThermalHessian_principal_positive g γ)] with a A F
  intro ι l _ lo hi L H u α β E T Q
  exact bf_threshold_nullspace A T (fun r p => (F r p).ne') rfl L H Q

/-- An explicit finite-energy negative direction and the sharp
dimension bound if the boundary form is perturbed through threshold.
This concerns the *modified* Robin coupling on the same finite-hair
geometry, not an instability of its physical coupling. -/
theorem actual_ordered_subcritical_negative {μ γ : ℝ} (U : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι → ℝ},
      Tendsto lo l (𝓝[>](qTR g γ a)) → Tendsto hi l atTop →
      ∀ {κ : ℝ}, κ<qLevelRobin μ g γ a →
      (∃ u : ℝ → ℝ, ∃ α β E : ℝ, QBFQuadraticTrial (qTR g γ a) μ u α β ∧ E<0 ∧
        Tendsto (fun i => qThermalHessianForm μ κ g γ a α u (lo i) (hi i)) l (𝓝 E)) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (S : QBFTrialSpace V ι l (qTR g γ a) μ κ
        (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) lo hi),
        (∀ v : V, v≠0 → S.energy v<0) → Module.finrank ℝ V≤1) := by
  filter_upwards [actual_thermal_jacobi_reference U Y g] with a A
  intro ι l _ lo hi L H κ K
  refine ⟨⟨_,_,_,_,A.test_mode,?_,bf_ground_attains_threshold A L H⟩,?_⟩
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr K) (sq_pos_of_ne_zero A.source)
  · intro V _ _ S N; exact bf_negative_index_at_most_one A L H S N

#print axioms actual_ordered_hair_static_positive
#print axioms actual_ordered_sharp_source_cost
#print axioms actual_ordered_subcritical_negative
end
end AdS4CFT3.Scalar.Thermal
