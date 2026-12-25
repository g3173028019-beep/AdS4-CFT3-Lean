import AdS4CFT3.QuantumGas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interaction mass of the exact ABJM matrix gas
The log of the actual two-particle factor, not a phase-space approximation,
has an expansion in positive, short-range exponential kernels. The total
Lebesgue mass is exactly π²k. At the diagonal the displayed real logarithm has
Lean's totalized value; the exact Boltzmann factor is *zero* there, and all
pointwise Boltzmann/log identifications explicitly exclude collisions.
-/

noncomputable section
namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter
open scoped Topology

def interaction (k t : ℝ) : ℝ := -2 * Real.log (Real.tanh (|t|/(2*k)))
def oddFreq (n : ℕ) : ℝ := 2*(n:ℝ)+1
def mode (k : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (4/oddFreq n)*Real.exp (-(oddFreq n/k)*|t|)

theorem oddFreq_pos (n : ℕ) : 0 < oddFreq n := by unfold oddFreq; positivity
theorem mode_nonneg (k : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ mode k n t := by
  unfold mode; have := oddFreq_pos n; positivity

private theorem tanh_half_decay (y : ℝ) :
    Real.tanh (y/2) = (1-Real.exp (-y))/(1+Real.exp (-y)) := by
  have he : Real.exp (-y) = (Real.exp (y/2))⁻¹ ^ 2 := by
    rw [Real.exp_neg, show y = y/2+y/2 by ring] <;>
      simp only [Real.exp_add]
    congr 1
    ring_nf
  rw [Real.tanh_eq, Real.exp_neg, he]
  have hp := Real.exp_pos (y/2)
  field_simp

private theorem tanh_abs_decay (k t : ℝ) :
    Real.tanh (|t|/(2*k)) = (1-Real.exp (-(|t|/k)))/(1+Real.exp (-(|t|/k))) := by
  rw [← tanh_half_decay]; congr 1; ring

private theorem decay_lt_one {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) :
    Real.exp (-(|t|/k)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (abs_pos.mpr ht) hk))

theorem exp_neg_interaction {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) :
    Real.exp (-interaction k t) = Real.tanh (t/(2*k))^2 := by
  have hp : 0 < Real.tanh (|t|/(2*k)) := by
    rw [tanh_abs_decay]; exact div_pos (sub_pos.mpr (decay_lt_one hk ht)) (by positivity)
  unfold interaction
  rw [show -(-2 * Real.log (Real.tanh (|t|/(2*k)))) =
    Real.log (Real.tanh (|t|/(2*k)))+Real.log (Real.tanh (|t|/(2*k))) by ring,
    Real.exp_add,Real.exp_log hp, ←sq]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_div,Real.tanh_neg,neg_sq]

theorem interaction_hasSum {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) :
    HasSum (fun n => mode k n t) (interaction k t) := by
  let u : ℝ := Real.exp (-(|t|/k))
  have hu : 0 < u := Real.exp_pos _
  have hu' : u < 1 := decay_lt_one hk ht
  have hs := (Real.hasSum_log_sub_log_of_abs_lt_one (x:=u) (by rw [abs_of_pos hu]; exact hu')).mul_left 2
  have hI : interaction k t = 2*(Real.log (1+u)-Real.log (1-u)) := by
    unfold interaction
    rw [tanh_abs_decay]
    change -2*Real.log ((1-u)/(1+u)) = _
    rw [Real.log_div (by linarith) (by positivity)]
    ring
  rw [hI]
  apply hs.congr_fun
  intro n
  dsimp [u,mode]
  rw [← Real.exp_natCast_mul]
  push_cast
  unfold oddFreq
  ring_nf

theorem finite_modes_le {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) (m : ℕ) :
    (∑ j ∈ Finset.range m, mode k j t) ≤ interaction k t := by
  rw [← (interaction_hasSum hk ht).tsum_eq]
  exact (interaction_hasSum hk ht).summable.sum_le_tsum _ (fun i _ => mode_nonneg k i t)

theorem odd_inv_square : HasSum (fun n => 1/(oddFreq n)^2) (Real.pi^2/8) := by
  let f (n : ℕ) := (1:ℝ)/(n:ℝ)^2
  have hf : HasSum f (Real.pi^2/6) := hasSum_zeta_two
  have he : HasSum (fun n => f (2*n)) (Real.pi^2/24) := by
    have hc := hf.mul_left (1/4:ℝ)
    rw [show Real.pi^2/24 = (1/4)*(Real.pi^2/6) by ring]
    apply hc.congr_fun
    intro n
    simp [f, mul_pow, div_eq_mul_inv]
    ring
  have ho : Summable (fun n => f (2*n+1)) := hf.summable.comp_injective
    (i := fun n : ℕ => 2*n+1) (by intro m n h; change 2*m+1=2*n+1 at h; omega)
  have hsum := (he.even_add_odd ho.hasSum).unique hf
  have hodd : ∑' n, f (2*n+1) = Real.pi^2/8 := by linarith
  rw [← hodd]
  apply ho.hasSum.congr_fun
  intro n; simp [f,oddFreq]

theorem mode_integral {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (∫ t, mode k n t) = 8*k/(oddFreq n)^2 := by
  have hω := oddFreq_pos n
  have hc : -(oddFreq n/k) < 0 := neg_neg_of_pos (div_pos hω hk)
  have habs := integral_comp_abs (f := fun t : ℝ => Real.exp (-(oddFreq n/k)*t))
  unfold mode
  rw [integral_const_mul,habs,integral_exp_mul_Ioi hc, mul_zero,Real.exp_zero]
  field_simp
  ring

theorem mode_integrable {k : ℝ} (hk : 0 < k) (n : ℕ) : Integrable (mode k n) := by
  by_contra h
  have he := integral_undef h
  rw [mode_integral hk] at he
  have h' := oddFreq_pos n
  exact (by positivity : 0 < 8*k/oddFreq n ^ 2).ne' he

/-- Exact interaction mass, attached to the finite-N tanh² factors. -/
theorem interaction_integral {k : ℝ} (hk : 0 < k) :
    (∫ t, interaction k t) = Real.pi^2*k := by
  have hmass : HasSum (fun n => ∫ t, mode k n t) (Real.pi^2*k) := by
    have h := odd_inv_square.mul_left (8*k)
    rw [show Real.pi^2*k = (8*k)*(Real.pi^2/8) by ring]
    apply h.congr_fun
    intro n; rw [mode_integral hk]; ring
  have hnorm : Summable (fun n => ∫ t, ‖mode k n t‖) := by
    simpa only [Real.norm_of_nonneg (mode_nonneg _ _ _)] using hmass.summable
  have hI := integral_tsum_of_summable_integral_norm (mode_integrable hk) hnorm
  rw [← hmass.tsum_eq, hI]
  apply integral_congr_ae
  have ha : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  exact ha.mono (fun t ht => (interaction_hasSum hk ht).tsum_eq.symm)

theorem interaction_integrable {k : ℝ} (hk : 0 < k) : Integrable (interaction k) := by
  by_contra h
  have he := integral_undef h
  rw [interaction_integral hk] at he
  exact (by positivity : 0 < Real.pi^2*k).ne' he

#print axioms interaction_integral

end AdS4CFT3.QuantumGas
