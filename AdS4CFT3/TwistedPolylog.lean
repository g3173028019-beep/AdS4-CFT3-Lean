import AdS4CFT3.TwistedIndex
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # The cubic Bethe interaction from the actual radial dilogarithm series
A same-side pair with separation t>0 contributes exp(−nt) with a sine
over n² (imaginary dilogarithm), or a cosine over n (real logarithm).
Integrating the microscopic series over the short-range radial coordinate
gives the cubic Bernoulli kernel g and the quadratic kernel g′; their
polynomial coefficients are not taken as separate continuum inputs. -/
noncomputable section
namespace AdS4CFT3.Twisted
open MeasureTheory Filter Set
private theorem b2 (x:ℝ):((Polynomial.bernoulli 2).map (algebraMap ℚ ℝ)).eval x=
    x^2-x+1/6 := by
  norm_num [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.map_add,Polynomial.map_monomial,
    Polynomial.eval_monomial,bernoulli_one,bernoulli_two,Nat.choose] <;>ring
private theorem b3 (x:ℝ):((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval x=
    x^3-3*x^2/2+x/2 := by
  norm_num [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.map_add,Polynomial.map_monomial,
    Polynomial.eval_monomial,bernoulli_one,bernoulli_two,bernoulli_three,Nat.choose] <;>ring
theorem tri_fourier {θ:ℝ}(hl:0≤θ)(hr:θ≤2*Real.pi):
    HasSum (fun n:ℕ=>Real.sin ((n:ℝ)*θ)/(n:ℝ)^3) (g 1 Real.pi θ/2) := by
  let x:=θ/(2*Real.pi)
  have hx:x∈Icc (0:ℝ) 1:=⟨div_nonneg hl (by positivity),(div_le_iff₀ (by positivity)).2 (by simpa using hr)⟩
  have hh:=hasSum_one_div_nat_pow_mul_sin (k:=1) one_ne_zero hx
  norm_num only [Nat.reduceMul,Nat.reduceAdd,one_pow,even_two.neg_one_pow,Nat.factorial] at hh
  rw [b3] at hh
  convert hh using 1
  · funext n;dsimp [x];rw [show 2*Real.pi*n*(θ/(2*Real.pi))=(n:ℝ)*θ by field_simp [Real.pi_ne_zero] <;>ring];ring
  · dsimp [x,g];field_simp [Real.pi_ne_zero] <;>ring
theorem di_fourier {θ:ℝ}(hl:0≤θ)(hr:θ≤2*Real.pi):
    HasSum (fun n:ℕ=>Real.cos ((n:ℝ)*θ)/(n:ℝ)^2) (gp 1 Real.pi θ/2) := by
  let x:=θ/(2*Real.pi)
  have hx:x∈Icc (0:ℝ) 1:=⟨div_nonneg hl (by positivity),(div_le_iff₀ (by positivity)).2 (by simpa using hr)⟩
  have hh:=hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero hx
  norm_num only [Nat.reduceMul,Nat.reduceAdd,one_pow,even_two.neg_one_pow,Nat.factorial] at hh
  rw [b2] at hh
  convert hh using 1
  · funext n;dsimp [x];rw [show 2*Real.pi*n*(θ/(2*Real.pi))=(n:ℝ)*θ by field_simp [Real.pi_ne_zero] <;>ring];ring
  · dsimp [x,gp];field_simp [Real.pi_ne_zero] <;>ring
def dampTerm (p:ℕ)(A:ℕ→ℝ)(n:ℕ)(t:ℝ):ℝ:=A n/(n:ℝ)^p*Real.exp (-(n:ℝ)*t)
def damped (p:ℕ)(A:ℕ→ℝ)(t:ℝ):ℝ:=∑' n:ℕ,dampTerm p A n t
private theorem term_int {p:ℕ}(hp:0<p)(A:ℕ→ℝ)(n:ℕ):
    IntegrableOn (dampTerm p A n) (Ioi (0:ℝ)) := by
  cases n with
  | zero=>unfold dampTerm;simp [zero_pow hp.ne']
  | succ n=>exact (integrableOn_exp_mul_Ioi (show -((n+1:ℕ):ℝ)<0 by exact neg_lt_zero.mpr (by positivity)) 0).const_mul _
theorem term_value {p:ℕ}(hp:0<p)(A:ℕ→ℝ)(n:ℕ):
    (∫t:ℝ in Ioi 0,dampTerm p A n t)=A n/(n:ℝ)^(p+1):=by
  cases n with
  | zero=>simp [dampTerm,zero_pow hp.ne']
  | succ n=>
    unfold dampTerm
    rw [integral_const_mul,integral_exp_mul_Ioi (show -((n+1:ℕ):ℝ)<0 by exact neg_lt_zero.mpr (by positivity))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,pow_succ];ring
private theorem term_norm {p:ℕ}(hp:0<p)(A:ℕ→ℝ)(n:ℕ):
    (∫t:ℝ in Ioi 0,‖dampTerm p A n t‖)=|A n|/(n:ℝ)^(p+1):=by
  rw [←term_value hp (fun j=>|A j|) n]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro t
  simp [dampTerm,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n :0≤(n:ℝ)),abs_of_pos (Real.exp_pos _)]
theorem integrated_series {p:ℕ}(hp:0<p)(A:ℕ→ℝ)(hA:∀n,|A n|≤1):
    (∫t:ℝ in Ioi 0,damped p A t)=∑'n:ℕ,A n/(n:ℝ)^(p+1) := by
  have hp':1<p+1:=by omega
  have hs:Summable (fun n:ℕ=>∫t:ℝ in Ioi 0,‖dampTerm p A n t‖):=by
    apply Summable.of_nonneg_of_le (fun n=>integral_nonneg fun t=>norm_nonneg _) _ (Real.summable_one_div_nat_pow.mpr hp')
    intro n;rw [term_norm hp];gcongr;exact hA n
  unfold damped
  rw [←integral_tsum_of_summable_integral_norm (term_int hp A) hs]
  exact tsum_congr (term_value hp A)
theorem microscopic_bethe_kernel {θ:ℝ}(hl:0≤θ)(hr:θ≤2*Real.pi):
    2*(∫t:ℝ in Ioi 0,damped 2 (fun n=>Real.sin (n*θ)) t)=g 1 Real.pi θ ∧
    2*(∫t:ℝ in Ioi 0,damped 1 (fun n=>Real.cos (n*θ)) t)=gp 1 Real.pi θ:=by
  constructor
  · rw [integrated_series (by norm_num:0<2) _ (fun _=>Real.abs_sin_le_one _),(tri_fourier hl hr).tsum_eq];ring
  · rw [integrated_series (by norm_num:0<1) _ (fun _=>Real.abs_cos_le_one _),(di_fourier hl hr).tsum_eq];ring
#print axioms microscopic_bethe_kernel
end AdS4CFT3.Twisted
