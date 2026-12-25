import AdS4CFT3.AnnularRTFiniteCore

/-!
# Fibers ending on the rotation axis

The angular projection ceases to be a valid coordinate at t=1. A regular
slice of a general surface can therefore have separate arms from each
rim to the axis. The radial one-form d(-1/t) calibrates each arm all the
way to t=1, even though the azimuthal coordinate itself degenerates.
Two such arms have cost at least that of the two disconnected caps.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem radial_support {t : ℝ} (T : t∈Ioc (0:ℝ) 1) (v w : ℝ) :
    v/t^2≤meridianLength t v w ∧ -(v/t^2)≤meridianLength t v w := by
  have g := ang_nonneg (Ioc_subset_Icc_self T)
  have u : |v|≤sqrt (v^2+ang t*w^2) := by
    rw [←sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg g (sq_nonneg _)))
  have b := div_le_div_of_nonneg_right ((le_abs_self v).trans u) (sq_nonneg t)
  have h := div_le_div_of_nonneg_right ((neg_le_abs v).trans u) (sq_nonneg t)
  exact ⟨b,by simpa only [neg_div,meridianLength] using h⟩

theorem reciprocal_height_d {c : MeridianCurve} {s : ℝ} (p : 0<c.height s)
    (D : HasDerivAt c.height (c.heightRate s) s) :
    HasDerivAt (fun x=> -(1/c.height x)) (c.heightRate s/c.height s^2) s := by
  apply ((hasDerivAt_const s (1:ℝ)).fun_div D p.ne').fun_neg.congr_deriv; ring

theorem radial_arm_bound {l h : ℝ} (O : l≤h) (c : MeridianCurve) (C : c.smoothOn (Icc l h))
    (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) 1) :
    |1/c.height l-1/c.height h|≤∫s in l..h,c.cost s := by
  let f := fun s=>c.heightRate s/c.height s^2
  have U : ContinuousOn f (uIcc l h) := by
    rw [uIcc_of_le O]
    apply C.2.1.div _ (fun s S=>pow_ne_zero _ (T s S).1.ne')
    exact (show ContinuousOn c.height (Icc l h) from fun s S=>(C.1 s S).1.continuousAt.continuousWithinAt).pow 2
  have FE := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s=> -(1/c.height s)) (f':=f) (fun s S=>by
    rw [uIcc_of_le O] at S; exact reciprocal_height_d (T s S).1 (C.1 s S).1) U.intervalIntegrable
  have H : ContinuousOn c.cost (uIcc l h) := by rw [uIcc_of_le O]; exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)
  have plus := intervalIntegral.integral_mono_on (μ:=volume) O U.intervalIntegrable H.intervalIntegrable
    (fun s S=>(radial_support (T s S) (c.heightRate s) (c.scaleRate s)).1)
  have minus := intervalIntegral.integral_mono_on (μ:=volume) O U.neg.intervalIntegrable H.intervalIntegrable
    (fun s S=>(radial_support (T s S) (c.heightRate s) (c.scaleRate s)).2)
  change (∫s in l..h, -(f s))≤_ at minus; rw [intervalIntegral.integral_neg,FE] at minus; rw [FE] at plus
  exact abs_le.mpr ⟨by linarith only [minus],by linarith only [plus]⟩

theorem one_axis_arm {l h : ℝ} (O : l≤h) (c : MeridianCurve) (C : c.smoothOn (Icc l h))
    (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) 1) (axis : c.height h=1) :
    1/c.height l-1≤(∫s in l..h,c.cost s) := by
  have H := radial_arm_bound O c C T; rw [axis,div_one] at H; exact (le_abs_self _).trans H

theorem split_axis_cut_bound {l h L H w : ℝ} (c d : MeridianCurve) (lc : l≤h) (ld : L≤H)
    (C : c.smoothOn (Icc l h)) (D : d.smoothOn (Icc L H))
    (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) 1) (S : ∀s∈Icc L H,d.height s∈Ioc (0:ℝ) 1)
    (ax : c.height h=1) (ay : d.height H=1) :
    2*optimizedHalf w≤(∫s in l..h,c.cost s)+(∫s in L..H,d.cost s)-1/c.height l-1/d.height L := by
  linarith only [optimized_le_caps w,one_axis_arm lc c C T ax,one_axis_arm ld d D S ay]

#print axioms radial_arm_bound
#print axioms split_axis_cut_bound
end AdS4CFT3.AnnularRT
