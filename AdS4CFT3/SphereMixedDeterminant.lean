import AdS4CFT3.SphereSchatten
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Minimal subtractions for the finite, stable double-trace Gaussian determinant
on round S³. Its renormalized spectral sum is defined only with an explicitly
chosen subtraction prescription. Local finite counterterm freedom is not fixed. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real Set MeasureTheory Filter
noncomputable section

/-- First m Born terms in log(1+x), not a determinant input. -/
def logPolynomial:ℕ→ℝ→ℝ
  | 0,_=>0
  | n+1,x=>logPolynomial n x+(-1:ℝ)^n*x^(n+1)/((n:ℝ)+1)
def signedTail (m:ℕ)(x:ℝ):ℝ:=(-1:ℝ)^m*(log (1+x)-logPolynomial m x)

private theorem unsignD (m:ℕ){x:ℝ}(hx:0<1+x):HasDerivAt (fun t=>log (1+t)-logPolynomial m t) (((-1:ℝ)^m*x^m)/(1+x)) x:=by
  induction m with
  | zero=>simpa only[logPolynomial,sub_zero,pow_zero,one_mul,one_div,id_eq] using (((hasDerivAt_id x).const_add 1).log hx.ne')
  | succ n ih=>
    have he:(fun t=>log (1+t)-logPolynomial (n+1) t)=fun t=> (log (1+t)-logPolynomial n t)-((-1:ℝ)^n*t^(n+1)/((n:ℝ)+1)):=by funext t;simp only[logPolynomial];ring
    rw[he];apply (ih.sub (((hasDerivAt_pow (n+1) x).const_mul ((-1:ℝ)^n)).div_const ((n:ℝ)+1))).congr_deriv
    push_cast;simp only[Nat.add_sub_cancel, pow_succ];field_simp[hx.ne',show (n:ℝ)+1≠0 by positivity];ring

private theorem signedD (m:ℕ){x:ℝ}(hx:0<1+x):HasDerivAt (signedTail m) (x^m/(1+x)) x:=by
  apply ((unsignD m hx).const_mul ((-1:ℝ)^m)).congr_deriv
  have E:(-1:ℝ)^m*(-1)^m=1:=by rw[←mul_pow];norm_num
  linear_combination (x^m/(1+x))*E
private theorem zeroPoly (m:ℕ):logPolynomial m 0=0:=by induction m with | zero=>rfl | succ n h=>simp[logPolynomial,h]

/-- Integral of a nonnegative *exact* remainder, not just a large-ℓ series. -/
theorem log_tail_integral (m:ℕ){x:ℝ}(hx:0≤x):signedTail m x=∫t in (0:ℝ)..x,t^m/(1+t):=by
  have C:ContinuousOn (fun t:ℝ=>t^m/(1+t)) (uIcc 0 x):=by
    rw[uIcc_of_le hx];exact (continuousOn_id.pow m).div (continuousOn_const.add continuousOn_id) (fun t ht=>show 1+t≠0 from (show 0<1+t by linarith[ht.1]).ne')
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (ht:t∈uIcc 0 x)=>signedD m (by rw[uIcc_of_le hx] at ht;linarith[ht.1])) C.intervalIntegrable
  simpa[signedTail,zeroPoly] using H.symm

/-- Positive two-sided bound is valid even where f kℓ≥1, so large coupling
introduces no spuriously required small-parameter hypothesis. -/
theorem log_tail_bounds (m:ℕ){x:ℝ}(hx:0≤x):
    x^(m+1)/(((m:ℝ)+1)*(1+x))≤signedTail m x ∧ signedTail m x≤x^(m+1)/((m:ℝ)+1):=by
  have AI:IntervalIntegrable (fun t:ℝ=>t^m) volume 0 x:=(continuous_id.pow m).intervalIntegrable _ _
  have BI:IntervalIntegrable (fun t:ℝ=>t^m/(1+t)) volume 0 x:=by
    apply ContinuousOn.intervalIntegrable;rw[uIcc_of_le hx];exact (continuousOn_id.pow m).div (continuousOn_const.add continuousOn_id) (fun t ht=>show 1+t≠0 from (show 0<1+t by linarith[ht.1]).ne')
  have Lo:=intervalIntegral.integral_mono_on hx (AI.div_const (1+x)) BI (fun t (ht:t∈Icc 0 x)=> by
    change t^m/(1+x)≤t^m/(1+t);exact div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (by linarith[ht.1]) (by linarith[ht.2]))
  have Hi:=intervalIntegral.integral_mono_on hx BI AI (fun t (ht:t∈Icc 0 x)=>by
    change t^m/(1+t)≤t^m;apply div_le_self (pow_nonneg ht.1 _) (by linarith[ht.1]))
  rw[intervalIntegral.integral_div,integral_pow] at Lo;rw[integral_pow] at Hi
  rw[log_tail_integral m hx];simp only[zero_pow (by omega : m+1≠0),sub_zero] at Lo Hi;constructor
  · simpa only[div_div] using Lo
  · exact Hi

private theorem cov_bound {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):conformalCov d l≤conformalCov d 0:=by
  induction l with
  | zero=>rfl
  | succ n ih=>rw[full_window_ratio hd hD];apply le_trans _ ih
               have T:((n:ℝ)+d)/((n:ℝ)+3-d)≤1:=(div_le_one (by linarith[Nat.cast_nonneg (α:=ℝ) n])).2 (by linarith)
               exact (mul_le_of_le_one_left (conformalCov_positive hd hD n).le T)

/-- Spherical spectral multiplicity times the sign-normalized, power-subtracted log. -/
def renormTerm (d f:ℝ)(m l:ℕ):ℝ:=((l:ℝ)+1)^2*signedTail m (f*conformalCov d l)

/-- Sharp necessary and sufficient criterion for the positive-term (equivalently
absolute) determinant sum, for *every finite positive* f. At equality it diverges.
For Δ=1 this requires all first three Born terms; the cube is logarithmic. -/
theorem renorm_det_summable_iff {d f:ℝ}(hd:1/2<d)(hD:d<3/2)(hf:0<f)(m:ℕ):
    Summable (renormTerm d f m) ↔ 3<(3-2*d)*((m:ℝ)+1):=by
  let p:=m+1
  let q:ℕ→ℝ:=fun l=>((l:ℝ)+1)^2*(conformalCov d l)^p
  have hq(l:ℕ):0≤q l:=mul_nonneg (sq_nonneg _) (pow_nonneg (conformalCov_positive hd hD l).le _)
  have S:Summable q ↔ 3<(3-2*d)*((m:ℝ)+1):=by
    have H:=covariance_schatten_iff hd hD (p:ℝ);simp only[rpow_natCast] at H;simpa only[p,Nat.cast_add_one,q] using H
  let A:=f^p/((m:ℝ)+1)
  let B:=((m:ℝ)+1)*(1+f*conformalCov d 0)/f^p
  have hp:0<(m:ℝ)+1:=by positivity
  have fP:0<f^p:=pow_pos hf _
  have bP:0<1+f*conformalCov d 0:=by have :=conformalCov_positive hd hD 0;positivity
  have cmp(l:ℕ):0≤renormTerm d f m l ∧ renormTerm d f m l≤A*q l ∧ q l≤B*renormTerm d f m l:=by
    let k:=conformalCov d l;let x:=f*k;let M:=((l:ℝ)+1)^2
    have kp:0<k:=conformalCov_positive hd hD l;have xp:0<x:=mul_pos hf kp
    obtain ⟨lo,hi⟩:=log_tail_bounds m xp.le
    have hl:0<1+x:=by positivity
    have B0:0≤signedTail m x:=(div_nonneg (pow_nonneg xp.le _) (mul_pos hp hl).le).trans lo
    have R: x^p≤((m:ℝ)+1)*(1+x)*signedTail m x:=by have T:=(div_le_iff₀ (mul_pos hp hl)).1 lo;dsimp[p];linear_combination T
    have X:x≤f*conformalCov d 0:=mul_le_mul_of_nonneg_left (cov_bound hd hD l) hf.le
    have Q:x^p≤((m:ℝ)+1)*(1+f*conformalCov d 0)*signedTail m x:=R.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1+x≤1+f*conformalCov d 0) hp.le) B0)
    have Xp:x^p=f^p*k^p:=mul_pow ..
    change 0≤M*signedTail m x ∧ M*signedTail m x≤A*(M*k^p) ∧ M*k^p≤B*(M*signedTail m x)
    refine ⟨mul_nonneg (sq_nonneg _) B0,?_,?_⟩
    · calc M*signedTail m x≤M*(x^p/((m:ℝ)+1)):=mul_le_mul_of_nonneg_left hi (sq_nonneg _)
           _=A*(M*k^p):=by rw[Xp];dsimp[A];ring
    · rw[Xp] at Q;unfold B;rw[div_mul_eq_mul_div];apply (le_div_iff₀ fP).2
      nlinarith only [mul_le_mul_of_nonneg_left Q (show 0≤M from sq_nonneg _)]
  rw[←S];constructor
  · intro H;exact .of_nonneg_of_le hq (fun l=>(cmp l).2.2) (H.mul_left B)
  · intro H;exact .of_nonneg_of_le (fun l=>(cmp l).1) (fun l=>(cmp l).2.1) (H.mul_left A)

/-- At the conformal point the third Born subtraction is essential. -/
theorem delta_one_three_subtractions {f:ℝ}(hf:0<f)(m:ℕ):
    Summable (renormTerm 1 f m) ↔ 3≤m:=by
  rw[renorm_det_summable_iff (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<3/2) hf];norm_num
  exact_mod_cast (show 3<m+1 ↔ 3≤m by omega)

#print axioms log_tail_integral
#print axioms renorm_det_summable_iff
end
end AdS4CFT3.Scalar.SphereFlow
