import AdS4CFT3.ThermalHairBaldBFZeroBalancedCoefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The finite BF response of the positive zero-balanced scalar series

Subtract its canonical logarithmic singularity coefficient by
coefficient. The remainder is absolutely summable even at x=1,
because b_n differs from its limit K by at most Kq/(n+1).
Dominated convergence gives the *actual* finite response constant,
not an assumed regular part of a hypergeometric function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

def remainderCoeff (c q : ℝ) (n : ℕ):=(weighted c q n-logCoefficient c q)/(n+1:ℕ)
def finiteCoefficient (c q : ℝ):=1+∑'n : ℕ,remainderCoeff c q n
def wave (c q x : ℝ):=1+∑'n : ℕ,coeff c q (n+1)*x^(n+1)
def remainder (c q x : ℝ):=∑'n : ℕ,remainderCoeff c q n*x^(n+1)

theorem abs_remainder_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ):
    |remainderCoeff c q n|≤logCoefficient c q*q/((n+1:ℕ):ℝ)^2:=by
  have K:=sharp_tail_bound cp qp n
  have p:0<((n+1:ℕ):ℝ):=by positivity
  unfold remainderCoeff
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (coefficient_bound cp qp n)) p.le),←neg_div,neg_sub]
  calc _≤(logCoefficient c q*q/((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ):=div_le_div_of_nonneg_right K.2 p.le
    _=_:=by rw [div_div,pow_two]

theorem summable_square_tail :
    Summable (fun n : ℕ=>1/((n+1:ℕ):ℝ)^2):=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective Nat.succ_injective

theorem remainder_summable {c q : ℝ} (cp : 1≤c) (qp : 0<q):Summable (remainderCoeff c q):=by
  have B:Summable (fun n : ℕ=>logCoefficient c q*q/((n+1:ℕ):ℝ)^2):=by
    simpa only [div_eq_mul_inv,one_mul] using summable_square_tail.mul_left (logCoefficient c q*q)
  exact B.of_norm_bounded (fun n=>by simpa [Real.norm_eq_abs] using abs_remainder_bound cp qp n)

theorem remainder_power_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|≤1):
    Summable (fun n : ℕ=>remainderCoeff c q n*x^(n+1)):=by
  have B:Summable (fun n=> ‖remainderCoeff c q n‖):=(remainder_summable cp qp).norm
  apply B.of_norm_bounded;intro n
  rw [norm_mul,norm_pow,Real.norm_eq_abs x]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem finite_wave_split {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1):
    wave c q x=1-logCoefficient c q*log (1-x)+remainder c q x:=by
  have L:=Real.hasSum_pow_div_log_of_abs_lt_one hx
  have T:=remainder_power_summable cp qp hx.le
  have s:=T.hasSum.add (L.mul_left (logCoefficient c q))
  have w:HasSum (fun n=>coeff c q (n+1)*x^(n+1))
      (remainder c q x+logCoefficient c q*(-log (1-x))):=by
    have eq:(fun n : ℕ=>remainderCoeff c q n*x^(n+1)+logCoefficient c q*(x^(n+1)/((n:ℝ)+1)))=
        (fun n : ℕ=>coeff c q (n+1)*x^(n+1)):=by
      funext n;dsimp [coeff,remainderCoeff];push_cast;ring
    rw [←eq];exact s
  unfold wave
  rw [w.tsum_eq];ring

theorem finite_remainder_limit {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    Tendsto (remainder c q) (𝓝[<](1:ℝ)) (𝓝 (∑'n : ℕ,remainderCoeff c q n)):=by
  have B:Summable (fun n=> ‖remainderCoeff c q n‖):=(remainder_summable cp qp).norm
  unfold remainder
  apply tendsto_tsum_of_dominated_convergence B
  · intro n
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r : ℝ=>r) (𝓝[<]1) (𝓝 1)).pow (n+1)).const_mul (remainderCoeff c q n)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x h
    intro n;rw [norm_mul,norm_pow,Real.norm_eq_abs x,abs_of_pos h.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h.1.le h.2.le)

theorem actual_zero_balanced_finite_part {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    Tendsto (fun x=>wave c q x+logCoefficient c q*log (1-x)) (𝓝[<](1:ℝ)) (𝓝 (finiteCoefficient c q)):=by
  apply ((finite_remainder_limit cp qp).const_add 1).congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x h
  have hx:|x|<1:=by simpa [abs_of_pos h.1] using h.2
  rw [finite_wave_split cp qp hx];ring

#print axioms summable_square_tail
#print axioms finite_wave_split
#print axioms actual_zero_balanced_finite_part
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
