import AdS4CFT3.HydroNonlinearRNNeutralTower
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact convergence radius of the neutral nonlinear susceptibility ladder

The normalized even Taylor coefficients of the connected fourth charge
response are computed from actual derivatives. Absolute convergence is
equivalent to 3α²<(4π)². At the critical real biases the terms do not
even tend to zero, although the exact horizon function is smooth there.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

def coefficient (n : ℕ) := ladder (2*n) 0/((2*n).factorial:ℝ)
def taylorTerm (x : ℝ) (n : ℕ) := coefficient n*x^(2*n)
def biasSquare (x : ℝ) := 3*x^2/scale^2
def ratioFactor (n : ℕ) := 1+3/(2*(n:ℝ)+2)

theorem coefficient_zero : coefficient 0=3/(2*scale) := by simp [coefficient,neutral_base.1]

theorem coefficient_recurrence (n : ℕ) :
    coefficient (n+1)= -(3/scale^2*ratioFactor n)*coefficient n := by
  unfold coefficient; rw [show 2*(n+1)=2*n+2 by omega,neutral_recursion]
  rw [Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n)]
  unfold ratioFactor; push_cast
  field_simp [scale_pos.ne',Nat.factorial_ne_zero,show 2*(n:ℝ)+2≠0 by positivity]; ring

theorem coefficient_nonzero (n : ℕ) : coefficient n≠0 := by
  apply div_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (2*n))
  intro z; apply (even_ladder_strict n).ne'; rw [z,mul_zero]

theorem finite_ratio (n : ℕ) : 1<ratioFactor n := by unfold ratioFactor; linarith only [show 0<3/(2*(n:ℝ)+2) by positivity]

theorem ratio_limit : Tendsto ratioFactor atTop (𝓝 1) := by
  have z:Tendsto (fun j:ℕ=>2*(j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have h:=((tendsto_const_nhds (x:=(3:ℝ))).div_atTop z).const_add 1
  change Tendsto (fun j:ℕ=>1+3/(2*(j:ℝ)+2)) atTop (𝓝 1)
  simpa only [add_zero] using h

theorem term_update (x : ℝ) (n : ℕ) :
    taylorTerm x (n+1)= -(biasSquare x*ratioFactor n)*taylorTerm x n := by
  unfold taylorTerm; rw [coefficient_recurrence,show 2*(n+1)=2*n+2 by omega,pow_add]
  unfold biasSquare; ring

theorem norm_update (x : ℝ) (n : ℕ) :
    ‖taylorTerm x (n+1)‖=biasSquare x*ratioFactor n*‖taylorTerm x n‖ := by
  rw [term_update,norm_mul,norm_neg,Real.norm_of_nonneg]
  have p:0≤biasSquare x := by unfold biasSquare; positivity
  exact mul_nonneg p (le_trans zero_le_one (finite_ratio n).le)

theorem term_nonzero {x : ℝ} (xn : x≠0) (n : ℕ) : taylorTerm x n≠0 :=
  mul_ne_zero (coefficient_nonzero n) (pow_ne_zero _ xn)

theorem inside_convergence (x : ℝ) (p : biasSquare x<1) : Summable (taylorTerm x) := by
  by_cases xn:x=0
  · subst x
    apply (summable_nat_add_iff 1).mp
    apply (summable_zero : Summable (fun _:ℕ=>(0:ℝ))).congr; intro n; symm
    unfold taylorTerm; rw [zero_pow (by omega : 2*(n+1)≠0),mul_zero]
  apply summable_of_ratio_test_tendsto_lt_one p (Eventually.of_forall (term_nonzero xn))
  have h:=ratio_limit.const_mul (biasSquare x)
  rw [mul_one] at h; apply h.congr; intro n
  rw [norm_update,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (term_nonzero xn n))]

theorem outside_divergence (x : ℝ) (p : 1≤biasSquare x) : ¬Summable (taylorTerm x) := by
  intro S
  have z:=S.tendsto_atTop_zero.norm
  have mono:Monotone (fun n=>‖taylorTerm x n‖) := by
    apply monotone_nat_of_le_succ; intro n; rw [norm_update]
    have e:1≤biasSquare x*ratioFactor n := by
      simpa only [one_mul] using mul_le_mul p (finite_ratio n).le zero_le_one (le_trans zero_le_one p)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right e (norm_nonneg (taylorTerm x n))
  have nonzero0:taylorTerm x 0≠0 := by simp [taylorTerm,coefficient_zero,scale_pos.ne']
  have lo:0<‖taylorTerm x 0‖ := norm_pos_iff.mpr nonzero0
  rw [norm_zero] at z
  obtain ⟨n,hn⟩:=(z.eventually_lt_const lo).exists
  exact (not_lt_of_ge (mono (Nat.zero_le n))) hn

theorem sharp_bias_radius (x : ℝ) :
    Summable (taylorTerm x) ↔ 3*x^2<scale^2 := by
  have sp:0<scale^2 := sq_pos_of_pos scale_pos
  have h:biasSquare x<1 ↔ 3*x^2<scale^2 := by unfold biasSquare; rw [div_lt_one sp]
  constructor
  · intro s; apply h.mp; by_contra! no; exact outside_divergence x no s
  · intro a; exact inside_convergence x (h.mpr a)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
