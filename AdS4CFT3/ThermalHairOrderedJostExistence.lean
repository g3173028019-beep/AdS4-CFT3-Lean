import AdS4CFT3.ThermalHairHorizonMemory
import AdS4CFT3.ThermalHairJostIndicialExistence

/-!
# A normalized nonzero, regular infalling mode on the actual finite-hair branch

The lapse, blackening factor, optical time, effective Jacobi potential,
horizon radius and temperature below are *all* the existing physical
branch functions. The Einstein-constraint backreaction is in U. No
global or local seed existence, analytic horizon ansatz, or ultraviolet
Robin boundary data is an input. Existence here is for the homogeneous
coupled master sector and is not yet a theorem that the boundary
retarded Green function is holomorphic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def qOrderedIngoingSeed (g γ a : ℝ) (z d : ℂ) (h : ℝ→ℂ) : Prop :=
  let R:=qTR g γ a
  let D:=qThermalHessianD g γ a
  let F:=qThermalHessianF g γ a
  let U:=qThermalHessianU g γ a
  Jost.ExteriorSeed R (Jost.phase z (qArealTortoise R D F)) (Jost.load z U) (Jost.principal (qArealSpeed D F)) d h

def qOrderedSeedDifferential (g γ a : ℝ) (z d : ℂ) (h : ℝ→ℂ) : Prop :=
  let R:=qTR g γ a
  let D:=qThermalHessianD g γ a
  let F:=qThermalHessianF g γ a
  let U:=qThermalHessianU g γ a
  Jost.Master R z (qArealSpeed D F) U h ∧
  h R=d ∧ Tendsto (deriv h) (𝓝[>]R)
    (𝓝 (Jost.indicial R (4*Real.pi*qMatchedTemperature g γ a) (qOrderedTipPotential g γ a) z d))

lemma qJost_background {R k U0 : ℝ} {D F U : ℝ→ℝ}
    (G : QCharNormalGeometry R k U0 D F U) (K : 0<k) (UC : ContinuousOn U (Ioi R)) :
    Jost.Background R k U0 (qArealSpeed D F) U (qArealTortoise R D F) :=
  ⟨G.optical.radius,K,G.optical.continuous,G.optical.positive,G.normal,UC,G.potential,
    fun _ h=>qArealTortoise_jet G.optical h⟩

theorem actual_ordered_regular_ingoing_seed (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,∀ z : ℂ,0≤z.re → ∀ d : ℂ,∃ h : ℝ→ℂ,
      qOrderedIngoingSeed g γ a z d h ∧ qOrderedSeedDifferential g γ a z d h ∧
      ∀ h' : ℝ→ℂ,qOrderedIngoingSeed g γ a z d h' → EqOn h' h (Ici (qTR g γ a)) := by
  filter_upwards [actual_ordered_surface_gravity g γ,actual_ordered_positive_temperature g γ,qThermal_path g γ] with a G T P
  have B:=qJost_background G (by positivity) (qAreal_jacobi_cont P.2.self_of_nhds)
  intro z hz d
  obtain ⟨h,E,M⟩:=B.exists_master_seed hz d
  exact ⟨h,E,⟨M,E.horizon,E.regular_derivative B hz⟩,fun _ E'=>Jost.exterior_seed_unique (B.admissible hz) E' E⟩

theorem actual_ordered_nonzero_laplace_solution (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,∀ z : ℂ,0≤z.re → ∃ h : ℝ→ℂ,qOrderedIngoingSeed g γ a z 1 h ∧
      qOrderedSeedDifferential g γ a z 1 h ∧ ∀ᶠ r in 𝓝[>](qTR g γ a),h r≠0 := by
  filter_upwards [actual_ordered_regular_ingoing_seed g γ] with a B
  intro z hz
  obtain ⟨h,E,M,_⟩:=B z hz 1
  have t:Tendsto h (𝓝[>](qTR g γ a)) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨h,E,M,t.eventually_ne one_ne_zero⟩

#print axioms actual_ordered_regular_ingoing_seed
#print axioms actual_ordered_nonzero_laplace_solution
end AdS4CFT3.Scalar.Thermal
