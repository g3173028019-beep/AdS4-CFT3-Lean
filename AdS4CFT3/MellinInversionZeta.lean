import AdS4CFT3.MellinR4Cut
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! # Exact moments for the protected, spin-four Lorentzian inversion integral
The odd Basel sum and a shifted tail produce π² as well as a rational
harmonic number. No protected OPE coefficient is input. -/
namespace AdS4CFT3.MellinInversionZeta
open Real MeasureTheory Filter Set Finset
noncomputable section
def I:Set ℝ:=Ioo 0 1
def mu:=volume.restrict I
def H (k:ℕ):ℚ:=∑i∈range (k+1),1/(i:ℚ)^2
def zeta (n:ℕ):ℝ:=1/(n:ℝ)^2
theorem evens:HasSum (fun n=>zeta (2*n)) (π^2/24):=by
  have e:=hasSum_zeta_two.mul_left (1/4:ℝ)
  convert! e.congr_fun (g:=fun n=>zeta (2*n)) ?_ using 1
  · ring
  · intro n;unfold zeta;push_cast;rw [mul_pow];ring_nf
theorem odds:HasSum (fun n=>zeta (2*n+1)) (π^2/8):=by
  have o:Summable (fun n=>zeta (2*n+1)):=hasSum_zeta_two.summable.comp_injective (i:=fun n=>2*n+1) (by intro a b h;change 2*a+1=2*b+1 at h;omega)
  have e:=tsum_even_add_odd evens.summable o;rw [evens.tsum_eq,show (∑'n,zeta n)=π^2/6 from hasSum_zeta_two.tsum_eq] at e
  convert! o.hasSum using 1;linarith
theorem tail (k:ℕ):HasSum (fun n=>zeta (n+(k+1))) (π^2/6-(H k:ℝ)):=by
  rw [hasSum_nat_add_iff]
  have g:(H k:ℝ)=∑i∈range (k+1),zeta i:=by unfold H zeta;push_cast;rfl
  rw [g,sub_add_cancel];exact hasSum_zeta_two
def term (k n:ℕ):ℝ:=let a:ℝ:=n+k+1;let b:ℝ:=2*n+1;1/(a^2*b)+2/(a*b^2)
theorem total (k:ℕ):HasSum (term k) ((π^2/3+(H k:ℝ))/(2*(k:ℝ)+1)):=by
  have a:=((odds.mul_left (4:ℝ)).sub (tail k)).div_const (2*(k:ℝ)+1)
  convert! a.congr_fun (g:=term k) ?_ using 1
  · ring
  · intro n;unfold term zeta;push_cast;field_simp <;>ring
theorem simple (n:ℕ):∫ t,t^n ∂mu=1/((n:ℝ)+1):=by
  unfold mu I;rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,integral_pow];simp
theorem int_pow (n:ℕ):Integrable (fun t:ℝ=>t^n) mu:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ((continuous_pow n).intervalIntegrable ..)
theorem int_logpow (n:ℕ):Integrable (fun t:ℝ=>t^n*(-log t)) mu:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ((intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.continuousOn_mul (continuous_pow n).continuousOn)
def prim (n:ℕ)(t:ℝ):=t^(n+1)*(1/((n:ℝ)+1)^2-log t/((n:ℝ)+1))
theorem primC (n:ℕ):Continuous (prim n):=by
  have e:prim n=fun t:ℝ=>t^(n+1)/((n:ℝ)+1)^2-(t^n*(t*log t))/((n:ℝ)+1):=by funext t;unfold prim;rw [pow_succ];ring
  rw [e];fun_prop (disch:=exact continuous_mul_log)
theorem primD (n:ℕ)(t:ℝ)(ht:0<t):HasDerivAt (prim n) (t^n*(-log t)) t:=by
  have e:=(hasDerivAt_pow (n+1) t).mul ((hasDerivAt_const t (1/((n:ℝ)+1)^2)).sub ((hasDerivAt_log ht.ne').div_const ((n:ℝ)+1)))
  convert! e using 1;simp only [Pi.sub_apply,Nat.add_one_sub_one];push_cast;rw [pow_succ];field_simp [ht.ne'] <;>ring
theorem logarithm (n:ℕ):∫t,t^n*(-log t) ∂mu=1/((n:ℝ)+1)^2:=by
  unfold mu I;rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (primC n).continuousOn (fun t ht=>primD n t ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (int_logpow n))]
  simp [prim]
#print axioms total
#print axioms logarithm
end
end AdS4CFT3.MellinInversionZeta
