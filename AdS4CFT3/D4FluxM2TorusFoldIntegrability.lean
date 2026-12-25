import AdS4CFT3.D4FluxM2TorusSmoothSheets
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Absolute integrability at the two equatorial folds

The positive supercritical torus has no polar endpoint. At each equatorial
join the graph over log radius has an inverse square-root singularity.
Factor its height squared by a continuous, *strictly positive* divided
difference on the corresponding half interval. The remaining power has
exponent −1/2, so any continuous numerator divided by the actual height
is absolutely integrable. Endpoint values of that representative are
irrelevant and no smooth extension of either singular graph is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusFoldIntegrability
open Real Set MeasureTheory
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusSmoothSheets
open D4FluxM2TorusTopology (Window)
def F (w C x:ℝ):ℝ:=1-(amplitude w C x)^2
def L {w C:ℝ} (W:Window w C):ℝ→ℝ:=dslope (F w C) W.lo
def R {w C:ℝ} (W:Window w C) (x:ℝ):ℝ:= -dslope (F w C) W.hi x
theorem F_jet {w:ℝ} (h:0<w) (C x:ℝ) : HasDerivAt (F w C)
    (-2*(amplitude w C x)^2*D4FluxM2TorusFirstIntegral.slope w x) x := by
  convert ((amp_jet h C x).pow 2).const_sub 1 using 1 <;> first | rfl | ring
theorem F_positive {w C x:ℝ} (i:shape w x<C) : 0<F w C x := by
  obtain ⟨l,u⟩:=ratio i
  unfold F; nlinarith [mul_pos (sub_pos.mpr u) (by linarith : 0<1+amplitude w C x)]
theorem F_at {w C x:ℝ} (i:shape w x=C) : F w C x=0 := by simp [F,amplitude,i]
theorem pivot_inside {w C:ℝ} (h:0<w) (W:Window w C) :
    W.lo<pivot w ∧ pivot w<W.hi := by
  have m:shape w ((W.lo+W.hi)/2)<C:=(W.inside _).mpr ⟨by linarith [W.gap],by linarith [W.gap]⟩
  exact (W.inside _).mp ((lower h _).trans_lt m)
theorem slope_cont {w C:ℝ} (h:0<w) (t:ℝ):Continuous (dslope (F w C) t) := by
  apply continuous_iff_continuousAt.mpr
  intro x;rcases eq_or_ne x t with rfl|n
  · exact continuousAt_dslope_same.mpr (F_jet h C x).differentiableAt
  · exact (continuousAt_dslope_of_ne n).mpr (F_jet h C x).continuousAt
theorem factor_lo {w C:ℝ} (W:Window w C) (x:ℝ) :
    (x-W.lo)*L W x=F w C x := by
  simpa only [L,smul_eq_mul] using sub_smul_dslope_of_zero (F_at W.low) x
theorem factor_hi {w C:ℝ} (W:Window w C) (x:ℝ) :
    (W.hi-x)*R W x=F w C x := by
  have z:=sub_smul_dslope_of_zero (F_at W.high) x
  rw [smul_eq_mul] at z;unfold R;linear_combination z
theorem L_positive {w C:ℝ} (h:0<w) (W:Window w C) {x:ℝ} (i:x∈Icc W.lo (pivot w)):
    0<L W x := by
  rcases i.1.lt_or_eq with t|e
  · exact pos_of_mul_pos_right ((factor_lo W x) ▸ F_positive ((W.inside _).mpr
      ⟨t,i.2.trans_lt (pivot_inside h W).2⟩)) (sub_nonneg.mpr t.le)
  · rw [←e,L,dslope_same,(F_jet h C _).deriv]
    have n:=(slope_neg h).mpr (pivot_inside h W).1
    have a:=exp_pos (shape w W.lo-C)
    change 0< -2*(exp (shape w W.lo-C))^2*_
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos a)) n
theorem R_positive {w C:ℝ} (h:0<w) (W:Window w C) {x:ℝ} (i:x∈Icc (pivot w) W.hi):
    0<R W x := by
  rcases i.2.lt_or_eq with t|e
  · exact pos_of_mul_pos_right ((factor_hi W x) ▸ F_positive ((W.inside _).mpr
      ⟨(pivot_inside h W).1.trans_le i.1,t⟩)) (sub_nonneg.mpr t.le)
  · rw [e,R,dslope_same,(F_jet h C _).deriv]
    have n:=(slope_pos h).mpr (pivot_inside h W).2
    have a:=exp_pos (shape w W.hi-C)
    change 0< -(-2*(exp (shape w W.hi-C))^2*_)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos a)) n)
theorem factor_power (a b z:ℝ) (p:0≤a) :
    z/sqrt b*a^(-(1/2:ℝ))=z/sqrt (a*b) := by
  rw [Real.sqrt_mul p,Real.rpow_neg p,←Real.sqrt_eq_rpow];ring
theorem lower_half {w C:ℝ} (h:0<w) (W:Window w C) {g:ℝ→ℝ} (hg:Continuous g) :
    IntervalIntegrable (fun x=>g x/height w C x) volume W.lo (pivot w) := by
  have u:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 (pivot w-W.lo):=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have i:IntervalIntegrable (fun x:ℝ=>(x-W.lo)^(-(1/2:ℝ))) volume W.lo (pivot w):=by
    simpa using u.comp_sub_right W.lo
  have c:ContinuousOn (fun x=>g x/sqrt (L W x)) (uIcc W.lo (pivot w)):=by
    rw [uIcc_of_le (pivot_inside h W).1.le]
    exact hg.continuousOn.div (Real.continuous_sqrt.comp (slope_cont h W.lo)).continuousOn
      fun _ hx=>(sqrt_pos.mpr (L_positive h W hx)).ne'
  apply (i.continuousOn_mul c).congr_uIoo
  intro x hx;rw [uIoo_of_le (pivot_inside h W).1.le] at hx
  change g x/sqrt (L W x)*(x-W.lo)^(-(1/2:ℝ))=g x/sqrt (F w C x)
  rw [factor_power _ _ _ (sub_nonneg.mpr hx.1.le),factor_lo]
theorem upper_half {w C:ℝ} (h:0<w) (W:Window w C) {g:ℝ→ℝ} (hg:Continuous g) :
    IntervalIntegrable (fun x=>g x/height w C x) volume (pivot w) W.hi := by
  have u:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 (W.hi-pivot w):=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have i:IntervalIntegrable (fun x:ℝ=>(W.hi-x)^(-(1/2:ℝ))) volume (pivot w) W.hi:=by
    simpa using (u.comp_sub_left W.hi).symm
  have c:ContinuousOn (fun x=>g x/sqrt (R W x)) (uIcc (pivot w) W.hi):=by
    rw [uIcc_of_le (pivot_inside h W).2.le]
    exact hg.continuousOn.div (Real.continuous_sqrt.comp (slope_cont h W.hi).neg).continuousOn
      fun _ hx=>(sqrt_pos.mpr (R_positive h W hx)).ne'
  apply (i.continuousOn_mul c).congr_uIoo
  intro x hx;rw [uIoo_of_le (pivot_inside h W).2.le] at hx
  change g x/sqrt (R W x)*(W.hi-x)^(-(1/2:ℝ))=g x/sqrt (F w C x)
  rw [factor_power _ _ _ (sub_nonneg.mpr hx.2.le),factor_hi]
theorem both {w C:ℝ} (h:0<w) (W:Window w C) {g:ℝ→ℝ} (hg:Continuous g) :
    IntervalIntegrable (fun x=>g x/height w C x) volume W.lo W.hi :=
  (lower_half h W hg).trans (upper_half h W hg)
end AdS4CFT3.D4FluxM2TorusFoldIntegrability
#print axioms AdS4CFT3.D4FluxM2TorusFoldIntegrability.both
