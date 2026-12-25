import AdS4CFT3.MellinMixedKKAngularMoments
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! # Physical logarithmic Kaluza–Klein charge density for the mixed cut

The Einstein leg enhances collinear intermediate momenta. In the internal
charge fraction 0<x<1 the normalized candidate is
(224/5π) x⁶ log((1+√(1−x²))/x). The density itself extends continuously
by zero to BOTH endpoints, although its scalar logarithm diverges at zero.
Here its moments are evaluated from the true one-dimensional integral. -/
namespace AdS4CFT3.MellinMixedKKLogDensity
open Real Filter MeasureTheory Set MellinKKPhaseSphere MellinMixedKKAngularMoments
open scoped Topology
noncomputable section
def L (x:ℝ):ℝ:=log (1+sqrt (1-x^2))-log x
def P (n:ℕ)(x:ℝ):ℝ:=x^(n+1)*L x
def ang (n:ℕ)(t:ℝ):ℝ:=cos t^(n+1)*(log (1+sin t)-log (cos t))
def J (n:ℕ):ℝ:=∫t in (0:ℝ)..(π/2),cos t^n
theorem pc (n:ℕ):Continuous (P n):=by
  have a:Continuous fun x:ℝ=>log (1+sqrt (1-x^2)):=by
    apply Continuous.log <;>first | fun_prop | intro x;positivity
  convert! ((continuous_id.pow (n+1)).mul a).sub ((continuous_id.pow n).mul continuous_mul_log) using 1
  funext x;unfold P L;simp only [id_eq,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,pow_succ];ring
theorem positiveAngle {t:ℝ}(ht:t∈Icc 0 (π/2)):0≤sin t:=
  sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
theorem ac (n:ℕ):ContinuousOn (ang n) (Icc 0 (π/2)):=by
  have a:ContinuousOn (fun x:ℝ=>log (1+sin x)) (Icc 0 (π/2)):=by
    apply ContinuousOn.log (continuous_const.add continuous_sin).continuousOn
    intro t ht;have a:=positiveAngle ht;change 1+sin t ≠ 0;linarith
  convert! ((continuous_cos.pow (n+1)).continuousOn.mul a).sub
      (((continuous_cos.pow n).mul (continuous_mul_log.comp continuous_cos)).continuousOn) using 1
  funext t;unfold ang;simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,pow_succ];ring
theorem change {t:ℝ}(ht:t∈Icc 0 (π/2))(n:ℕ):P n (cos t)=ang n t:=by
  unfold P L ang
  rw [show 1-cos t^2=sin t^2 by linarith [sin_sq_add_cos_sq t],sqrt_sq (positiveAngle ht)]
theorem derivative {t:ℝ}(ht:t∈Ioo 0 (π/2))(n:ℕ):
    HasDerivAt (ang (n+1)) (cos t^(n+1)-((n:ℝ)+2)*(sin t*ang n t)) t:=by
  have sp:0<1+sin t:=by have :=positiveAngle ⟨ht.1.le,ht.2.le⟩;linarith
  have cp:0<cos t:=cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have v:=(((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_sin t)).log sp.ne').sub ((hasDerivAt_cos t).log cp.ne')
  have w:cos t*(cos t/(1+sin t)-(-sin t)/cos t)=1:=by
    field_simp [sp.ne',cp.ne'];nlinarith [sin_sq_add_cos_sq t]
  have q:=((hasDerivAt_cos t).pow (n+1+1)).mul v
  convert! q using 1
  unfold ang;push_cast;simp only [Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,zero_add,Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  rw [pow_succ (cos t) (n+1)]
  linear_combination -(cos t^(n+1))*w
theorem per_integral (n:ℕ):((n:ℝ)+2)*(∫x in (0:ℝ)..1,P n x)=J (n+1):=by
  have H:0≤π/2:=by positivity
  have ci:IntervalIntegrable (fun t=>cos t^(n+1)) volume 0 (π/2):=(continuous_cos.pow _).intervalIntegrable _ _
  have si:IntervalIntegrable (fun t=>sin t*ang n t) volume 0 (π/2):=(continuous_sin.continuousOn.mul (ac n)).intervalIntegrable_of_Icc H
  have v:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le H (ac (n+1)) (fun t ht=>derivative ht n) (ci.sub (si.const_mul _))
  rw [intervalIntegral.integral_sub ci (si.const_mul _),intervalIntegral.integral_const_mul] at v
  have e:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2) (f:=cos) (f':=fun t=> -sin t) (g:=P n) (fun t _=>hasDerivAt_cos t) continuous_sin.neg.continuousOn (pc n)
  rw [cos_zero,cos_pi_div_two,intervalIntegral.integral_symm 0 1] at e
  have eq:(∫t in (0:ℝ)..(π/2),(P n ∘ cos) t*(-sin t))= -(∫t in (0:ℝ)..(π/2),sin t*ang n t):=by
    rw [←intervalIntegral.integral_neg];apply intervalIntegral.integral_congr;intro t ht
    rw [uIcc_of_le H] at ht
    simp only [Function.comp_apply,change ht];ring
  rw [eq] at e
  simp only [ang,cos_zero,cos_pi_div_two,sin_zero,sin_pi_div_two,one_pow,zero_pow (by omega:n+1+1≠0),
    zero_mul,one_mul,add_zero,log_one,sub_zero,sub_self] at v
  have same:=neg_inj.mp e
  unfold J;rw [←same];exact (sub_eq_zero.mp v).symm
/-- Independent actual density moments, without assigning the integrated
answer a distribution by definition. -/
def D (d:ℕ):ℝ:=224/(5*π)*(∫x in (0:ℝ)..1,P (2*d+5) x)
theorem Jstep (n:ℕ):J (n+2)=((n:ℝ)+1)/((n:ℝ)+2)*J n:=by
  unfold J;rw [integral_cos_pow n]
  simp [cos_pi_div_two,cos_zero,sin_zero,sin_pi_div_two]
theorem J6:J 6=5*π/32:=by
  have z:J 0=π/2:=by simp [J]
  have a:=Jstep 4;have b:=Jstep 2;have c:=Jstep 0;norm_num at a b c;rw [a,b,c,z];ring
theorem raw (d:ℕ):D d*((2*(d:ℝ)+7))=224/(5*π)*J (2*d+6):=by
  unfold D
  have e:=per_integral (2*d+5);push_cast at e
  linear_combination (224/(5*π))*e
theorem Dzero:D 0=1:=by have t:=raw 0;rw [show 2*0+6=6 by decide,J6] at t;push_cast at t;field_simp [pi_ne_zero] at t;linarith
theorem Dstep (d:ℕ):D (d+1)*(2*(d:ℝ)+9)*(2*(d:ℝ)+8)=D d*(2*(d:ℝ)+7)^2:=by
  have a:=raw (d+1);have b:=raw d
  rw [show 2*(d+1)+6=(2*d+6)+2 by omega,Jstep] at a;push_cast at a
  have c:2*(d:ℝ)+6+2≠0:=by positivity
  rw [show 2*((d:ℝ)+1)+7=2*d+9 by ring] at a
  calc
    _=(224/(5*π)*((2*(d:ℝ)+6+1)/(2*d+6+2)*J (2*d+6)))*(2*d+8):=by rw [a]
    _=(224/(5*π)*J (2*d+6))*(2*d+7):=by field_simp [c,pi_ne_zero];ring
    _=_:=by rw [←b];ring
#print axioms per_integral
#print axioms Dstep
end
end AdS4CFT3.MellinMixedKKLogDensity
