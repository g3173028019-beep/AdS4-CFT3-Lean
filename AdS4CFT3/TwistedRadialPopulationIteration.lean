import AdS4CFT3.TwistedRadialLogCosts
import Mathlib.Algebra.Order.Floor.Semiring
/-!
# Iterating a strict population gain until a finite-rank contradiction

A rank-N sample cannot sustain a fixed multiplicative growth of excess
population for more than O(log N) rounds. If each geometric enlargement
costs a factor A N, the resulting microscopic exclusion radius has log
cost O((log N)^2), small compared with sqrt N. The argument operates on
finite populations and never assumes convergence of the empirical roots.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Real Finset Filter
open scoped Topology

def gain : ℝ := 4/3
def rounds (n : ℕ) : ℕ := ⌈Real.log (n:ℝ)/Real.log gain⌉₊+1
def excludedScale (n : ℕ) (L A : ℝ) : ℝ := L/(A*(n:ℝ))^rounds n

theorem gain_gt_one : 1<gain := by norm_num [gain]

theorem population_overflow {n : ℕ} (hn : 0<n) : (n:ℝ)<gain^rounds n := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have g := Real.log_pos gain_gt_one
  have lower := (div_le_iff₀ g).mp (Nat.le_ceil (Real.log n/Real.log gain))
  apply (Real.log_lt_log_iff np (pow_pos (zero_lt_one.trans gain_gt_one) _)).mp
  rw [Real.log_pow,rounds,Nat.cast_add_one]
  linarith only [lower,g]

theorem gain_induction (h : ℕ→ℝ) (M : ℕ) (start : 1≤h 0)
    (step : ∀ j,j<M → 1≤h j → gain*h j≤h (j+1)) :
    ∀ j,j≤M → gain^j≤h j := by
  intro j
  induction j with
  | zero => simpa using fun _ : 0≤M => start
  | succ j ih =>
    intro bound
    have prior := ih (by omega)
    have one := (one_le_pow₀ gain_gt_one.le).trans prior
    rw [pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left prior (zero_lt_one.trans gain_gt_one).le).trans (step j (by omega) one)

theorem round_cap {n : ℕ} (hn : 0<n) :
    (rounds n:ℝ)≤Real.log (n:ℝ)/Real.log gain+2 := by
  have one : 1≤(n:ℝ) := by exact_mod_cast hn
  have p := div_nonneg (Real.log_nonneg one) (Real.log_pos gain_gt_one).le
  have c := Nat.ceil_lt_add_one p
  rw [rounds,Nat.cast_add_one]
  linarith

theorem log_square_decay :
    Tendsto (fun n : ℕ=>(Real.log (n:ℝ))^2/Real.sqrt n) atTop (𝓝 0) := by
  have p : Tendsto (fun x : ℝ=>(Real.log x)^2/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).tendsto_div_nhds_zero
  exact p.comp tendsto_natCast_atTop_atTop

theorem quadratic_log_decay (a b c : ℝ) :
    Tendsto (fun n : ℕ=>(a+b*Real.log n+c*(Real.log n)^2)/Real.sqrt n) atTop (𝓝 0) := by
  simpa [add_div,mul_div_assoc] using
    ((const_root_decay a).add (log_root_decay.const_mul b)).add (log_square_decay.const_mul c)

/-- Uniform exclusion radius with a constant coefficient L≤1 and
dilation A N. Its reciprocal is allowed to be quasipolynomial in rank. -/
theorem exclusion_log_cost {L A : ℝ} (Lp : 0<L) (L1 : L≤1) (A1 : 1≤A) :
    Tendsto (fun n : ℕ=>Real.log (1+(excludedScale n L A)⁻¹)/Real.sqrt n) atTop (𝓝 0) := by
  let g := Real.log gain
  have gp : 0<g := Real.log_pos gain_gt_one
  let a := Real.log 2-Real.log L+2*Real.log A
  let b := Real.log A/g+2
  let c := 1/g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (quadratic_log_decay a b c)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have Np : 0<(n:ℝ) := by exact_mod_cast hn
    have pos : 0<excludedScale n L A := div_pos Lp (pow_pos (mul_pos (zero_lt_one.trans_le A1) Np) _)
    exact div_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr pos.le])) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have N1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have Np := zero_lt_one.trans_le N1
    have Ap := zero_lt_one.trans_le A1
    have base : 1≤A*(n:ℝ) := one_le_mul_of_one_le_of_one_le A1 N1
    have pw := one_le_pow₀ (n:=rounds n) base
    have pp : 0<(A*(n:ℝ))^rounds n := zero_lt_one.trans_le pw
    let x := excludedScale n L A
    have xp : 0<x := div_pos Lp pp
    have x1 : x≤1 := (div_le_one pp).mpr (L1.trans pw)
    have inv : 1≤x⁻¹ := (one_le_inv₀ xp).mpr x1
    have bound : Real.log (1+x⁻¹)≤Real.log 2-Real.log x := by
      rw [sub_eq_add_neg,←Real.log_inv,←Real.log_mul (by norm_num : (2:ℝ)≠0) (inv_ne_zero xp.ne')]
      exact Real.log_le_log (by positivity) (by linarith)
    have eq : Real.log x = Real.log L-(rounds n:ℝ)*(Real.log A+Real.log n) := by
      rw [show x=L/(A*(n:ℝ))^rounds n from rfl,Real.log_div Lp.ne' pp.ne',Real.log_pow,Real.log_mul Ap.ne' Np.ne']
    have cost := mul_le_mul_of_nonneg_right (round_cap hn) (add_nonneg (Real.log_nonneg A1) (Real.log_nonneg N1))
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    change Real.log (1+x⁻¹)≤_
    rw [eq] at bound
    dsimp [a,b,c,g]
    simp only [div_eq_mul_inv,one_mul] at cost ⊢
    nlinarith only [bound,cost]

#print axioms population_overflow
#print axioms exclusion_log_cost
end AdS4CFT3.Twisted.RadialPinning
