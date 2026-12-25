import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Detailed balance for a density operator, and the singular thermal factor

At a fixed frequency take the spectral convention `2 Im χ = S⁺ − S⁻`.
The sign corresponds to positive electric susceptibility. We prove the
detailed-balance part for *actual finite Gibbs sums*, for arbitrary energy
degeneracies and arbitrary squared density matrix elements obeying
hermiticity. The continuum KMS state is not constructed by this module.
The final filter theorem uses only two measured spectral identities and is
suited to a retarded function diverging on a narrow sound peak.
-/

noncomputable section
open Filter Real
open scoped BigOperators Topology

namespace AdS4CFT3.Planar.Hydro.Spectral.Gibbs

/-- Unnormalised strength of transitions carrying energy `ω` in a finite
thermal ensemble. `A i j` is the squared matrix element (a real number). -/
def transition {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (ω : ℝ) : ℝ :=
  ∑ i, ∑ j, if E j - E i = ω then Real.exp (-β * E i) * A i j else 0

def partition {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) : ℝ :=
  ∑ i, Real.exp (-β * E i)

def intensity {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (ω : ℝ) : ℝ :=
  transition β E A ω / partition β E

/-- The equal-gap condition alone replaces the Boltzmann weight of the
final state by the detailed-balance factor times that of the initial state. -/
theorem reverse_weight {β u v ω : ℝ} (gap : v - u = ω) :
    Real.exp (-β * v) = Real.exp (-β * ω) * Real.exp (-β * u) := by
  rw [← Real.exp_add]
  congr 1
  rw [← gap]
  ring

/-- Pair the transitions with their reversed transitions. This does not
choose eigenvectors in degenerate subspaces or assume a unique transition
at the selected `ω`. -/
theorem reversed_transitions {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (herm : ∀ i j, A i j = A j i) (ω : ℝ) :
    transition β E A (-ω) = Real.exp (-β * ω) * transition β E A ω := by
  classical
  unfold transition
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases g : E j - E i = ω
  · have gr : E i - E j = -ω := by linarith
    simp only [if_pos g, if_pos gr]
    rw [reverse_weight (β := β) g, herm j i]
    ring
  · have gr : E i - E j ≠ -ω := fun h => g (by linarith)
    simp [g, gr]

theorem partition_positive {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) : 0 < partition β E := by
  classical
  unfold partition
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem intensity_nonnegative {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (ω : ℝ) : 0 ≤ intensity β E A ω := by
  unfold intensity transition
  apply div_nonneg _ (partition_positive β E).le
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (Real.exp_pos _).le (hA i j)
  · exact le_rfl

/-- The normalized positive-frequency and negative-frequency sides obey KMS;
the partition function cancels without a partition-function approximation. -/
theorem finite_detailed_balance {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (herm : ∀ i j, A i j = A j i) (ω : ℝ) :
    intensity β E A (-ω) = Real.exp (-β * ω) * intensity β E A ω := by
  unfold intensity
  rw [reversed_transitions β E A herm]
  ring

/-- In an interacting continuum system this is a physical interface:
detailed balance and the retarded commutator convention, not a Lorentzian
or a hydrodynamic assumption on the line shape. -/
structure PairAt (β ω plus minus absorb : ℝ) : Prop where
  kms : minus = Real.exp (-β * ω) * plus
  commutator : 2 * absorb = plus - minus

theorem finite_pair {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (herm : ∀ i j, A i j = A j i) (ω : ℝ) :
    PairAt β ω (intensity β E A ω) (intensity β E A (-ω))
      ((intensity β E A ω - intensity β E A (-ω)) / 2) :=
  ⟨finite_detailed_balance β E A herm ω, by ring⟩

theorem PairAt.balance {β ω p m R : ℝ} (H : PairAt β ω p m R) :
    (1 - Real.exp (-β * ω)) * p = 2 * R := by
  rw [H.commutator, H.kms]
  ring

theorem thermal_ne {β ω : ℝ} (b : β ≠ 0) (w : ω ≠ 0) :
    1 - Real.exp (-β * ω) ≠ 0 := by
  intro z
  have e : Real.exp (-β * ω) = 1 := by linarith
  have v : -β * ω = 0 := Real.exp_injective (by simpa using e)
  exact mul_ne_zero (neg_ne_zero.mpr b) w v

/-- Invert the factor only at a nonzero frequency. At `ω=0` a static
delta contribution need not be determined by a retarded commutator. -/
theorem PairAt.unsymmetrized {β ω p m R : ℝ} (H : PairAt β ω p m R)
    (b : β ≠ 0) (w : ω ≠ 0) : p = 2 * R / (1 - Real.exp (-β * ω)) := by
  apply (eq_div_iff (thermal_ne b w)).2
  simpa [mul_comm] using H.balance

theorem thermal_slope (β : ℝ) :
    Tendsto (fun ω : ℝ => (1 - Real.exp (-β * ω)) / ω)
      (𝓝[≠]0) (𝓝 β) := by
  have lin : HasDerivAt (fun ω : ℝ => -β * ω) (-β) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-β)
  have d : HasDerivAt (fun ω : ℝ => 1 - Real.exp (-β * ω)) β 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub lin.exp using 1 <;> simp
  simpa [div_eq_mul_inv, mul_comm] using d.tendsto_slope_zero

def thermalGain (β ω : ℝ) : ℝ := ω / (1 - Real.exp (-β * ω))

theorem thermal_gain_limit {β : ℝ} (hb : β ≠ 0) :
    Tendsto (thermalGain β) (𝓝[≠]0) (𝓝 (1 / β)) := by
  change Tendsto (fun ω : ℝ => ω / (1 - Real.exp (-β * ω))) _ _
  simpa only [one_div, inv_div] using (thermal_slope β).inv₀ hb

/-- A scale-independent transfer lemma. If a rescaled absorptive response
`k R` is known and the Jacobian `j/(k ω)` is known, detailed balance
gives the rescaled Wightman density. No interchange of limit and integral. -/
theorem scaled_intensity {ι : Type*} {l : Filter ι}
    {β k₀ j₀ : ℝ} {ω k j p m R : ι → ℝ} (hb : β ≠ 0)
    (hw : Tendsto ω l (𝓝[≠]0))
    (hk : ∀ᶠ i in l, k i ≠ 0)
    (kms : ∀ᶠ i in l, PairAt β (ω i) (p i) (m i) (R i))
    (absorb : Tendsto (fun i => k i * R i) l (𝓝 k₀))
    (jac : Tendsto (fun i => j i / (k i * ω i)) l (𝓝 j₀)) :
    Tendsto (fun i => j i * p i) l (𝓝 (2 / β * k₀ * j₀)) := by
  have gain := (thermal_gain_limit hb).comp hw
  have lim := ((gain.const_mul 2).mul absorb).mul jac
  have target : 2 * (1 / β) * k₀ * j₀ = 2 / β * k₀ * j₀ := by ring
  rw [target] at lim
  apply lim.congr'
  filter_upwards [hk, kms, (tendsto_nhdsWithin_iff.mp hw).2] with i kn H wn
  have wn' : ω i ≠ 0 := wn
  rw [H.unsymmetrized hb wn']
  change 2 * thermalGain β (ω i) * (k i * R i) * (j i / (k i * ω i)) = _
  unfold thermalGain
  field_simp [kn, wn', thermal_ne hb wn'] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.Gibbs
