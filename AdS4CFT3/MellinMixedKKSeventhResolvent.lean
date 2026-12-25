import AdS4CFT3.MellinMixedKKAngularDividedDifference
/-!
# A smooth blind mode splits the physical charge response everywhere

The perturbation was designed to preserve optical coefficients through
order six; it nevertheless has a strictly positive Stieltjes readout
for every inward displacement 0<h<1. The sign follows from an identity
with the positive square of the unobserved mode. It does not follow
just by retaining a leading Taylor coefficient near h=0.
-/
namespace AdS4CFT3.MellinMixedKKSeventhResolvent
open MeasureTheory Set
open scoped Interval
open MellinMixedKKSeventhAngularMode (mode density leg)
open MellinMixedKKInvisibleSevenMoments (u)
open MellinMixedKKAngularDividedDifference (poly divided difference source exterior divided_zero quadratic_norm)
noncomputable section
def deviation (h:ℝ) : ℝ := ∫t in (0:ℝ)..1,mode t/(1-h*u t)
def squared (h:ℝ) : ℝ := ∫t in (0:ℝ)..1,(mode t*mode t)/(1-h*u t)
def signal (s h:ℝ) : ℝ := ∫t in (0:ℝ)..1,density s t/(1-h*u t)
theorem range_u {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : 1/2≤u t ∧ u t≤1 := by
  obtain ⟨ht0,ht1⟩:=ht
  unfold u;constructor <;> nlinarith [sq_nonneg t,mul_nonneg ht0 (sub_nonneg.mpr ht1)]
theorem denominator {h t:ℝ} (h0:0<h) (h1:h<1) (t0:t∈Icc (0:ℝ) 1) : 0<1-h*u t := by
  have E:=mul_le_mul_of_nonneg_left (range_u t0).2 h0.le;linarith
theorem mode_cont : Continuous mode :=leg.continuous
theorem u_cont : Continuous u :=by unfold u;fun_prop
theorem with_den {h:ℝ} (h0:0<h) (h1:h<1) {f:ℝ→ℝ} (F:Continuous f) :
    IntervalIntegrable (fun t=>f t/(1-h*u t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact F.continuousOn.div (continuous_const.sub (continuous_const.mul u_cont)).continuousOn
    (fun t ht=>(denominator h0 h1 ht).ne')
theorem divided_cont (w:ℝ) : Continuous (fun t=>divided w (u t)) := by
  unfold divided;apply continuous_finsetSum
  intro i _;exact continuous_const.mul (u_cont.pow _)
theorem norm_identity {h:ℝ} (h0:0<h) (h1:h<1) :
    poly h⁻¹*deviation h=squared h := by
  let w:=h⁻¹
  have IA : IntervalIntegrable (fun t=>mode t*mode t/(1-h*u t)) volume 0 1 :=
    with_den h0 h1 (mode_cont.mul mode_cont)
  have IB : IntervalIntegrable (fun t=>w*(mode t*divided w (u t))) volume 0 1 :=
    ((continuous_const (y:=w)).mul (mode_cont.mul (divided_cont w))).intervalIntegrable _ _
  unfold deviation squared
  rw [←intervalIntegral.integral_const_mul]
  calc
    _=∫t in (0:ℝ)..1,mode t*mode t/(1-h*u t)+w*(mode t*divided w (u t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have DD:=difference w (u t)
      rw [source] at DD
      have E:poly w=mode t+(w-u t)*divided w (u t):=by linarith only [DD]
      change poly w*(mode t/(1-h*u t))=_
      rw [E]
      unfold w;field_simp [(denominator h0 h1 ht).ne',h0.ne'] <;> ring
    _=_:=by rw [intervalIntegral.integral_add IA IB,intervalIntegral.integral_const_mul,divided_zero,mul_zero,add_zero]
theorem norm_bounds {h:ℝ} (h0:0<h) (h1:h<1) :
    1/29 ≤ squared h ∧ squared h ≤ 1/(29*(1-h)) := by
  have M : IntervalIntegrable (fun t=>mode t*mode t) volume 0 1 := (mode_cont.mul mode_cont).intervalIntegrable _ _
  have E : IntervalIntegrable (fun t=>mode t*mode t/(1-h*u t)) volume 0 1 :=
    with_den h0 h1 (mode_cont.mul mode_cont)
  have U : IntervalIntegrable (fun t=>(1-h)⁻¹*(mode t*mode t)) volume 0 1 :=
    ((continuous_const (y:=(1-h)⁻¹)).mul (mode_cont.mul mode_cont)).intervalIntegrable _ _
  unfold squared
  constructor
  · rw [←quadratic_norm]
    apply intervalIntegral.integral_mono_on zero_le_one M E
    intro t ht
    apply (le_div_iff₀ (denominator h0 h1 ht)).2
    have ht0:0≤u t:=by linarith [(range_u ht).1]
    nlinarith only [mul_nonneg (mul_self_nonneg (mode t)) (mul_nonneg h0.le ht0)]
  · calc
      _≤∫t in (0:ℝ)..1,(1-h)⁻¹*(mode t*mode t) := by
        apply intervalIntegral.integral_mono_on zero_le_one E U
        intro t ht
        rw [mul_comm (1-h)⁻¹,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (mul_self_nonneg _) (by linarith)
          (by linarith [mul_le_mul_of_nonneg_left (range_u ht).2 h0.le])
      _=_:=by rw [intervalIntegral.integral_const_mul,quadratic_norm];field_simp [show 1-h≠0 by linarith]
theorem positive {h:ℝ} (h0:0<h) (h1:h<1) : 0<deviation h := by
  have Q:1≤h⁻¹:=by rw [←one_div];exact (le_div_iff₀ h0).2 (by linarith)
  have E:=norm_identity h0 h1
  have P:=exterior Q
  have G:0<squared h:=lt_of_lt_of_le (by norm_num) (norm_bounds h0 h1).1
  exact (mul_pos_iff_of_pos_left P).mp (E.symm ▸ G)
theorem signal_linear (s:ℝ) {h:ℝ} (h0:0<h) (h1:h<1) :
    signal s h=signal 0 h+s*deviation h := by
  let f (t:ℝ):=1/(1-h*u t)
  let g (t:ℝ):=mode t/(1-h*u t)
  have HF : IntervalIntegrable f volume 0 1 :=with_den h0 h1 (continuous_const (y:=(1:ℝ)))
  have HG : IntervalIntegrable (fun t=>s*g t) volume 0 1 :=(with_den h0 h1 mode_cont).const_mul s
  have Z:(fun t:ℝ=>density 0 t/(1-h*u t))=f:=by funext t;simp [density,f]
  have V:(fun t:ℝ=>density s t/(1-h*u t))=(fun t=>f t+s*g t):=by
    funext t;unfold density f g;ring
  unfold signal deviation
  rw [Z,V,intervalIntegral.integral_add HF HG,intervalIntegral.integral_const_mul]
theorem strictly_ordered {s t h:ℝ} (st:s<t) (h0:0<h) (h1:h<1) :
    signal s h < signal t h := by
  have A:=signal_linear s h0 h1
  have B:=signal_linear t h0 h1
  linarith only [A,B,mul_lt_mul_of_pos_right st (positive h0 h1)]
#print axioms norm_identity
#print axioms strictly_ordered
end
end AdS4CFT3.MellinMixedKKSeventhResolvent
