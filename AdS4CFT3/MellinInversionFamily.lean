import AdS4CFT3.MellinProtectedLoop
/-! # Euler–Stieltjes identification for every integer lightcone spin
Rodrigues' identity supplies the actual Legendre numerator. All lower-order
derivatives vanish at BOTH endpoints, for any n, by polynomial divisibility. -/
namespace AdS4CFT3.MellinInversionFamily
open Real MeasureTheory Set Finset Polynomial MellinLegendre MellinInversionZeta
open MellinInversionEuler MellinInversionLegendre
noncomputable section
def r (n:ℕ):ℝ[X]:=X^n*(1-X)^n
def dg (n i:ℕ):ℝ[X]:=derivative^[i] (r n)
def pol (n:ℕ):ℝ[X]:=(shiftedLegendre n).map (Int.castRingHom ℝ)
def L (n:ℕ)(t:ℝ):=∑k∈range (n+1),(A n k:ℝ)*t^k
theorem eval_L (n:ℕ)(t:ℝ):(pol n).eval t=L n t:=by
  simp only [pol,shiftedLegendre,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,L,A]
  push_cast;simp
theorem endpoints (n i:ℕ)(hi:i<n):(dg n i).eval 0=0 ∧ (dg n i).eval 1=0:=by
  have h0:X^n ∣ r n:=⟨(1-X)^n,rfl⟩
  have h1:(1-X)^n ∣ r n:=⟨X^n,mul_comm _ _⟩
  obtain ⟨f,ef⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd i h0
  obtain ⟨g,eg⟩:=pow_sub_dvd_iterate_derivative_of_pow_dvd i h1
  have ne:n-i≠0:=by omega
  constructor
  · simp only [dg,ef,eval_mul,eval_pow,eval_X,zero_pow ne,zero_mul]
  · simp only [dg,eg,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,zero_pow ne,zero_mul]
theorem rod (n:ℕ):dg n n=(n.factorial:ℝ[X])*(pol n):=by
  have d:=congrArg (fun p:ℤ[X]=>p.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simpa only [dg,r,pol,←iterate_derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_natCast] using d.symm
def st (n m:ℕ)(x:ℝ):=∫t,L n t*t^m*(x+t)⁻¹ ∂mu
def E (n:ℕ)(x:ℝ):=∫t,t^n*(1-t)^n/(x+t)^(n+1) ∂mu
theorem ladder (n i m:ℕ)(hh:i+m=n){x:ℝ}(hx:0<x):
    (m.factorial:ℝ)*T (dg n i) (m+1) x=T (dg n n) 1 x:=by
  induction m generalizing i with
  | zero=>simp_all
  | succ m ih=>
    have ep:=endpoints n i (by omega)
    have step:=by_parts (dg n i) m hx ep.1 ep.2
    have next:=ih (i+1) (by omega)
    have di:(dg n i).derivative=dg n (i+1):=by simp only [dg,Function.iterate_succ_apply']
    rw [di] at step;rw [Nat.factorial_succ];push_cast;linear_combination (m.factorial:ℝ)*step+next
theorem physicalEuler (n:ℕ){x:ℝ}(hx:0<x):E n x=st n 0 x:=by
  have H:=ladder n 0 n (by omega) hx
  have a:T (dg n 0) (n+1) x=E n x:=by unfold T dg r E;simp
  have b:T (dg n n) 1 x=(n.factorial:ℝ)*st n 0 x:=by
    rw [rod];unfold T st;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t
    simp [eval_L,div_eq_mul_inv];ring
  rw [a,b] at H;exact mul_left_cancel₀ (by positivity:(n.factorial:ℝ)≠0) H
#print axioms physicalEuler
end
end AdS4CFT3.MellinInversionFamily
