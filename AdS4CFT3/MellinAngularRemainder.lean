import AdS4CFT3.MellinLoopAsymptotic
import AdS4CFT3.MellinPureMoment
/-! # All-orders angular inversion with an actual signed remainder
The angular factor is a Stieltjes integral. Subtracting any finite number
of terms gives an alternating, rigorously bounded error even on the
unbounded x-ray; no globally convergent Taylor series is presumed. -/
namespace AdS4CFT3.MellinAngularRemainder
open Real MeasureTheory Filter Set MellinInversionZeta MellinInversionResolvent
open MellinInversionFamily (physicalEuler)
open MellinInversionSequence (u v P Q W ui vi up vp)
noncomputable section
def θ:ℕ→ℝ→ℝ
  | 0 => MellinInversionFubini.theta
  | k+1 => fun x=>(1/(2*(k:ℝ)+1)-θ k x)/x
def θf (k:ℕ)(x y:ℝ):=y^(2*k)/(1+x*y^2)
theorem θci (k:ℕ){x:ℝ}(hx:0<x):Integrable (θf k x) mu:=by
  apply MellinInversionLegendre.ci;unfold θf;fun_prop (disch:=intro y hy;positivity)
theorem represented (k:ℕ){x:ℝ}(hx:0<x):θ k x=∫y,θf k x y ∂mu:=by
  induction k with
  | zero=>simpa [θ,θf,MellinInversionFubini.theta] using (MellinInversionResolvent.theta hx).symm
  | succ k ih=>
    have r:(∫y,θf k x y ∂mu)+x*(∫y,θf (k+1) x y ∂mu)=1/(2*(k:ℝ)+1):=by
      rw [←integral_const_mul,←integral_add (θci k hx) ((θci (k+1) hx).const_mul x),←show (∫ y,y^(2*k) ∂mu)=1/(2*(k:ℝ)+1) by simpa using MellinInversionZeta.simple (2*k)]
      apply integral_congr_ae;filter_upwards with y;unfold θf
      rw [show 2*(k+1)=2*k+2 by omega,pow_add];field_simp <;>ring
    change (1/(2*(k:ℝ)+1)-θ k x)/x=_;rw [ih];apply (div_eq_iff hx.ne').2;linear_combination -r
theorem θbound (k:ℕ){x:ℝ}(hx:0<x):0≤θ k x ∧ θ k x≤1/(2*(k:ℝ)+1):=by
  rw [represented k hx,←show (∫ y,y^(2*k) ∂mu)=1/(2*(k:ℝ)+1) by simpa using MellinInversionZeta.simple (2*k)]
  constructor
  · apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hp:0<y:=hy.1;unfold θf;positivity
  · apply integral_mono_ae (θci k hx) (MellinInversionLegendre.ci (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hp:0<y:=hy.1;unfold θf;exact div_le_self (by positivity) (by nlinarith [mul_nonneg hx.le (sq_nonneg y)])
theorem measurable_θ (k:ℕ):Measurable (θ k):=by
  induction k with
  | zero=>unfold θ MellinInversionFubini.theta;fun_prop
  | succ k ih=>unfold θ;fun_prop
def g (n m k:ℕ)(x:ℝ):=u n m x*θ k x
def A (n m k:ℕ):=∫x,g n m k x ∂nu
theorem u_nonneg (n m:ℕ){x:ℝ}(hx:0<x):0≤u n m x:=by
  unfold u;rw [←physicalEuler n hx];exact mul_nonneg (pow_nonneg hx.le _) (MellinLoopRegge.E_pos _ hx).le
theorem gi (n m k:ℕ)(hm:m<n):Integrable (g n m k) nu:=by
  apply ((ui n m hm).mul_const (1/(2*(k:ℝ)+1))).mono'
  · unfold g;exact (ui n m hm).aestronglyMeasurable.mul (measurable_θ k).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have u0:=u_nonneg n m hx;have b:=θbound k hx
    rw [Real.norm_eq_abs,g,abs_of_nonneg (mul_nonneg u0 b.1)];exact mul_le_mul_of_nonneg_left b.2 u0
theorem bounds (n m k:ℕ)(hm:m<n):0≤A n m k ∧ A n m k≤(P n m:ℝ)/(2*(k:ℝ)+1):=by
  constructor
  · apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (u_nonneg n m hx) (θbound k hx).1
  · rw [←up _ _ hm,div_eq_mul_one_div,←integral_mul_const];apply integral_mono_ae (gi n m k hm) ((ui n m hm).mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact mul_le_mul_of_nonneg_left (θbound k hx).2 (u_nonneg n m hx)
theorem identity (n m:ℕ)(hm:m<n):A n m 0=(Q n m:ℝ)+(W n m:ℝ)*π^2:=by exact vp n m hm
theorem adjacent (n m k:ℕ)(hm:m+1<n):A n m k+A n (m+1) (k+1)=(P n m:ℝ)/(2*(k:ℝ)+1):=by
  unfold A;rw [←integral_add (gi _ _ _ (by omega)) (gi _ _ _ hm),←up _ _ (by omega),div_eq_mul_one_div,←integral_mul_const]
  apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp:0<x:=hx;unfold g u;rw [θ,pow_succ];field_simp <;>ring
def expQ (n m k:ℕ):ℕ→ℚ
  | 0 => 0
  | s+1 => P n m/(2*(k:ℚ)+1)-expQ n (m+1) (k+1) s
theorem exact_rem (n m k K:ℕ)(hm:m+K<n):A n m k=(expQ n m k K:ℝ)+(-1)^K*A n (m+K) (k+K):=by
  induction K generalizing m k with
  | zero=>simp [expQ]
  | succ K ih=>
    have r:=adjacent n m k (by omega);have e:=ih (m+1) (k+1) (by omega)
    rw [show m+1+K=m+(K+1) by omega,show k+1+K=k+(K+1) by omega] at e
    rw [expQ,pow_succ];push_cast;linear_combination r-e
theorem signed (n m k K:ℕ)(hm:m+K<n):
    0≤(-1:ℝ)^K*(A n m k-(expQ n m k K:ℝ)) ∧
    (-1:ℝ)^K*(A n m k-(expQ n m k K:ℝ))≤(P n (m+K):ℝ)/(2*((k+K:ℕ):ℝ)+1):=by
  rw [exact_rem n m k K hm,add_sub_cancel_left,←mul_assoc,←mul_pow];norm_num
  simpa only [Nat.cast_add] using bounds n (m+K) (k+K) hm
#print axioms signed
end
end AdS4CFT3.MellinAngularRemainder
