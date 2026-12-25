import AdS4CFT3.ThermalHairBaldBFZeroBalancedFinitePart
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The actual zero-balanced scalar series has two justified radial jets

The positive coefficients are bounded by K/(n+1). On every smaller
open real disk, the first- and second-derivative series have summable
majorants. The ordinary derivatives are therefore the termwise sums,
with no formal series differentiation at the logarithmic boundary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def waveD (c q x : ℝ):=∑'n : ℕ,weighted c q n*x^n
def waveDD (c q x : ℝ):=∑'n : ℕ,(n:ℝ)*weighted c q n*x^(n-1)

theorem coeff_succ_bound {c q : ℝ} (cp : 1≤c) (qp : 0<q) (n : ℕ):
    0≤coeff c q (n+1) ∧ coeff c q (n+1)≤logCoefficient c q:=by
  have p:=weighted_positive (by linarith : 0<c) qp n
  dsimp [coeff]
  refine ⟨div_nonneg p.le (by positivity),?_⟩
  have j:((n+1:ℕ):ℝ)≥1:=by exact_mod_cast (Nat.succ_pos n)
  exact (div_le_self p.le j).trans (coefficient_bound cp qp n)

theorem coeff_jet (c q x : ℝ) (n : ℕ):
    HasDerivAt (fun t=>coeff c q (n+1)*t^(n+1)) (weighted c q n*x^n) x:=by
  apply (((hasDerivAt_id' x).fun_pow (n+1)).const_mul (coeff c q (n+1))).congr_deriv
  dsimp [coeff];push_cast;field_simp <;> ring

theorem weighted_jet (c q x : ℝ) (n : ℕ):
    HasDerivAt (fun t=>weighted c q n*t^n) ((n:ℝ)*weighted c q n*x^(n-1)) x:=by
  apply (((hasDerivAt_id' x).fun_pow n).const_mul (weighted c q n)).congr_deriv
  ring

theorem waveD_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1):
    Summable (fun n : ℕ=>weighted c q n*x^n):=by
  have A:Summable (fun n : ℕ=>|x|^n):=summable_geometric_of_lt_one (abs_nonneg _) hx
  apply (A.mul_left (logCoefficient c q)).of_norm_bounded
  intro n
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weighted_positive (by linarith : 0<c) qp n).le]
  exact mul_le_mul_of_nonneg_right (coefficient_bound cp qp n) (pow_nonneg (abs_nonneg _) _)

theorem wave_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1):
    Summable (fun n : ℕ=>coeff c q (n+1)*x^(n+1)):=by
  have A:Summable (fun n : ℕ=>|x|^n):=summable_geometric_of_lt_one (abs_nonneg _) hx
  apply ((A.comp_injective Nat.succ_injective).mul_left (logCoefficient c q)).of_norm_bounded
  intro n
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (coeff_succ_bound cp qp n).1]
  exact mul_le_mul_of_nonneg_right (coeff_succ_bound cp qp n).2 (pow_nonneg (abs_nonneg _) _)

theorem wave_first_jet {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1):
    HasDerivAt (wave c q) (waveD c q x) x:=by
  let t:ℝ:=(|x|+1)/2
  have tp:0<t:=by dsimp [t];linarith [abs_nonneg x]
  have tx:|x|<t:=by dsimp [t];linarith
  have t1:t<1:=by dsimp [t];linarith
  have major:Summable (fun n : ℕ=>logCoefficient c q*t^n):=
    (summable_geometric_of_lt_one tp.le t1).mul_left _
  let D:=Ioo (-t) t
  have xD:x∈D:=abs_lt.mp tx
  have zeroD:(0:ℝ)∈D:=⟨by linarith,tp⟩
  have J:HasDerivAt (fun y=>∑'n : ℕ,coeff c q (n+1)*y^(n+1)) (waveD c q x) x:=by
    apply hasDerivAt_tsum_of_isPreconnected major (isOpen_Ioo) (isPreconnected_Ioo)
      (fun n y _=>coeff_jet c q y n) _ zeroD (wave_summable cp qp (by norm_num : |(0:ℝ)|<1)) xD
    intro n y h
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weighted_positive (by linarith : 0<c) qp n).le]
    exact mul_le_mul (coefficient_bound cp qp n) (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr h).le _) (pow_nonneg (abs_nonneg _) _) (logCoefficient_positive cp qp).le
  unfold wave;exact J.const_add 1

theorem wave_second_bound {c q t : ℝ} (cp : 1≤c) (qp : 0<q) (tp : 0<t) (t1 : t<1):
    Summable (fun n : ℕ=>(logCoefficient c q/t)*(n:ℝ)*t^n):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖t‖<1 by simpa [Real.norm_eq_abs,abs_of_pos tp] using t1)
  simpa only [pow_one,mul_assoc] using A.mul_left (logCoefficient c q/t)

theorem wave_second_jet {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1):
    HasDerivAt (waveD c q) (waveDD c q x) x:=by
  let t:ℝ:=(|x|+1)/2
  have tp:0<t:=by dsimp [t];linarith [abs_nonneg x]
  have tx:|x|<t:=by dsimp [t];linarith
  have t1:t<1:=by dsimp [t];linarith
  let D:=Ioo (-t) t
  have xD:x∈D:=abs_lt.mp tx
  have zeroD:(0:ℝ)∈D:=⟨by linarith,tp⟩
  unfold waveD waveDD
  apply hasDerivAt_tsum_of_isPreconnected (wave_second_bound cp qp tp t1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _=>weighted_jet c q y n) _ zeroD (waveD_summable cp qp (by norm_num : |(0:ℝ)|<1)) xD
  intro n y h
  cases n with
  | zero=>simp
  | succ n=>
    simp only [norm_mul,norm_pow,Real.norm_eq_abs,Nat.succ_sub_one,abs_of_nonneg (weighted_positive (by linarith : 0<c) qp (n+1)).le]
    rw [pow_succ]
    have e:(logCoefficient c q/t)*((n+1:ℕ):ℝ)*(t^n*t)=((n+1:ℕ):ℝ)*logCoefficient c q*t^n:=by
      field_simp [tp.ne'] <;> ring
    rw [e,abs_of_nonneg (by positivity : 0≤((n+1:ℕ):ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (coefficient_bound cp qp (n+1)) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr h).le _) (pow_nonneg (abs_nonneg _) _) (mul_nonneg (by positivity) (logCoefficient_positive cp qp).le)

#print axioms wave_first_jet
#print axioms wave_second_jet
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
