import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The Taylor-subtracted positive logarithm, including its global
remainder estimate outside the Taylor disk. Used for spectral Gaussian
determinants at arbitrarily small scalar BF exponents. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set MeasureTheory
noncomputable section

def logTail : ℕ → ℝ → ℝ
  | 0, x => Real.log (1+x)
  | m+1, x => logTail m x + (-x)^(m+1)/((m:ℝ)+1)

lemma logTail_polynomial (m:ℕ)(x:ℝ):logTail m x=Real.log (1+x)+∑i∈Finset.range m,(-x)^(i+1)/((i:ℝ)+1):=by
  induction m with
  | zero => simp [logTail]
  | succ m M=>rw[logTail,M,Finset.sum_range_succ];ring
lemma logTail_zero (m:ℕ):logTail m 0=0:=by simp [logTail_polynomial]
lemma logTail_one (x:ℝ):logTail 1 x=Real.log (1+x)-x:=by simp [logTail,sub_eq_add_neg]
lemma logTail_meas (m:ℕ):Measurable (logTail m):=by
  induction m with
  | zero => change Measurable (fun x:ℝ=>Real.log (1+x));fun_prop
  | succ m M=> change Measurable (fun x:ℝ=>logTail m x+(-x)^(m+1)/((m:ℝ)+1));fun_prop

lemma logTail_deriv (m:ℕ){x:ℝ}(X:0≤x):HasDerivAt (logTail m) ((-x)^m/(1+x)) x:=by
  have T:0<1+x:=by linarith
  induction m with
  | zero =>
    change HasDerivAt (fun t:ℝ=>Real.log (1+t)) ((-x)^0/(1+x)) x
    simpa only[pow_zero] using ((hasDerivAt_id' x).const_add 1).log T.ne'
  | succ m M=>
    have J:=M.add (((hasDerivAt_id' x).neg.fun_pow (m+1)).div_const ((m:ℝ)+1))
    apply J.congr_deriv
    change (-x)^m/(1+x)+((m+1:ℕ):ℝ)*(-x)^(m+1-1)*(-1)/((m:ℝ)+1)=(-x)^(m+1)/(1+x)
    simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp [T.ne',(Nat.cast_add_one_pos (α:=ℝ) m).ne']
    ring

/-- A polynomial UV counterterm really removes the first m powers globally
on the positive stable half-axis; no small-eigenvalue Taylor assumption. -/
theorem logTail_bound (m:ℕ){x:ℝ}(X:0≤x):‖logTail m x‖≤x^(m+1):=by
  have D:∀y∈Icc (0:ℝ) x,‖(-y)^m/(1+y)‖≤x^m:=by
    intro y H;have Y:0≤y:=H.1;have P:0<1+y:=by linarith
    rw[norm_div,norm_pow,norm_neg,Real.norm_eq_abs,abs_of_nonneg Y,Real.norm_eq_abs,abs_of_pos P]
    exact (div_le_self (pow_nonneg Y _) (by linarith)).trans (pow_le_pow_left₀ Y H.2 m)
  have C:‖logTail m x-logTail m 0‖≤x^m*‖x-0‖:=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun y (hy:y∈Icc (0:ℝ) x)=>(logTail_deriv m hy.1).hasDerivWithinAt) D (convex_Icc _ _) (left_mem_Icc.mpr X) (right_mem_Icc.mpr X)
  simpa only[logTail_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg X,pow_succ] using C
#print axioms logTail_bound
end
end AdS4CFT3.Scalar.Thermal
