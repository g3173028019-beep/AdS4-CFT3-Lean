import AdS4CFT3.MellinInversionLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Euler's actual h=7 lightcone block equals the Stieltjes resolvent
Six endpoint-safe integrations by parts convert the positive Euler integrand
to the signed Legendre numerator; this is not a definition of the block as
the desired Stieltjes expression. -/
namespace AdS4CFT3.MellinInversionEuler
open Real MeasureTheory Set Polynomial MellinInversionZeta MellinInversionLegendre
noncomputable section
def R:ℕ→ℝ[X]
 | 0=>X^6*(X-1)^6
 | 1=>6*X^5*(X-1)^5*(2*X-1)
 | 2=>6*X^4*(X-1)^4*(22*X^2-22*X+5)
 | 3=>60*X^3*(X-1)^3*(2*X-1)*(11*X^2-11*X+2)
 | 4=>360*X^2*(X-1)^2*(33*X^4-66*X^3+45*X^2-12*X+1)
 | 5=>720*X*(X-1)*(2*X-1)*(66*X^4-132*X^3+84*X^2-18*X+1)
 | _=>720*(924*X^6-2772*X^5+3150*X^4-1680*X^3+420*X^2-42*X+1)
theorem polys (i:Fin 6):(R i).derivative=R (i.val+1) ∧ (R i).eval 0=0 ∧ (R i).eval 1=0:=by
  fin_cases i <;>norm_num [R,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.C_eq_natCast,map_ofNat] <;>ring
def T (p:ℝ[X])(q:ℕ)(x:ℝ):=∫t,p.eval t/(x+t)^q ∂mu
theorem by_parts (p:ℝ[X])(n:ℕ){x:ℝ}(hx:0<x)(z:p.eval 0=0)(o:p.eval 1=0):
    ((n:ℝ)+1)*T p (n+2) x=T p.derivative (n+1) x:=by
  let f (t:ℝ):=p.eval t/(x+t)^(n+1)
  have d (t:ℝ)(ht:t∈Icc 0 1):HasDerivAt f
      (p.derivative.eval t/(x+t)^(n+1)-((n:ℝ)+1)*(p.eval t/(x+t)^(n+2))) t:=by
    have st:0<x+t:=by linarith [ht.1]
    have D:=(p.hasDerivAt t).div ((((hasDerivAt_id t).const_add x).pow (n+1))) (by change (x+t)^(n+1)≠0;positivity)
    convert! D using 1;simp only [id_eq,Nat.add_one_sub_one,Pi.pow_apply,Pi.add_apply];push_cast;rw [show n+2=(n+1)+1 by omega]
    simp only [pow_succ];field_simp [st.ne'] <;>ring
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  have int (p:ℝ[X])(k:ℕ):Integrable (fun t=>p.eval t/(x+t)^k) mu:=ci (by fun_prop (disch:=intro t ht;exact pow_ne_zero _ (hd t ht)))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f:=f) (by unfold f;fun_prop (disch:=intro t ht;exact pow_ne_zero _ (hd t ht))) (fun t ht=>d t (Ioo_subset_Icc_self ht))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ((int p.derivative (n+1)).sub ((int p (n+2)).const_mul _)))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  change (∫t,p.derivative.eval t/(x+t)^(n+1)-((n:ℝ)+1)*(p.eval t/(x+t)^(n+2)) ∂mu)=f 1-f 0 at E
  rw [integral_sub (int p.derivative _) ((int p _).const_mul _),integral_const_mul] at E
  dsimp [f] at E;rw [o,z,zero_div,zero_div,sub_self] at E;unfold T;linear_combination -E
def euler (x:ℝ):=∫t,t^6*(1-t)^6/(x+t)^7 ∂mu
theorem also_stieltjes {x:ℝ}(hx:0<x):euler x=st 0 x:=by
  have a (i:Fin 6):((6:ℝ)-i)*T (R i) (7-i.val) x=T (R (i.val+1)) (6-i.val) x:=by
    have d:=by_parts (R i) (5-i.val) hx (polys i).2.1 (polys i).2.2
    rw [(polys i).1] at d
    fin_cases i <;>norm_num at d ⊢ <;>exact d
  have start:euler x=T (R 0) 7 x:=by
    unfold euler T;apply integral_congr_ae;filter_upwards with t;simp [R];ring
  have last:T (R 6) 1 x=720*st 0 x:=by
    unfold T st;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;rw [eqpoly];simp [R];ring
  have h0:=a 0;have h1:=a 1;have h2:=a 2;have h3:=a 3;have h4:=a 4;have h5:=a 5
  norm_num at h0 h1 h2 h3 h4 h5;rw [start];linear_combination (120*h0+24*h1+6*h2+2*h3+h4+h5+last)/720
#print axioms also_stieltjes
end
end AdS4CFT3.MellinInversionEuler
