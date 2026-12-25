import AdS4CFT3.AnnularRTActionKink

/-!
# A finite-cutoff inequality with no assumed convergence of fiber areas

The flux primitive minus 1/t is monotone on the whole positive polar
chart. Its value at a physical boundary is fixed by the already computed
on-shell finite action. Thus *every finite piece* joining two circular
cut points satisfies the optimized lower barrier for its measured end
separation. No pointwise finite-area limit is needed for this estimate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def residual (a t : ℝ) := chargePrimitive (waistCharge a) a-chargePrimitive (waistCharge a) t-1/t

theorem support_below_radial {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (q : ℝ) : intercept t q≤1/t^2 := by
  have p := sqrt_pos.mpr (ang_pos I)
  have H : sqrt (margin t q)≤sqrt (ang t) :=
    sqrt_le_sqrt (sub_le_self _ (mul_nonneg (sq_nonneg _) (pow_nonneg I.1.le _)))
  calc intercept t q ≤ sqrt (ang t)/(t^2*sqrt (ang t)) := div_le_div_of_nonneg_right H (mul_nonneg (sq_nonneg _) p.le)
       _ = _ := by field_simp [I.1.ne',p.ne']

theorem residual_derivative {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (residual a) (1/t^2-intercept t (waistCharge a)) t := by
  apply (((primitive_d I (waistCharge a)).const_sub (chargePrimitive (waistCharge a) a)).fun_sub
    ((hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) I.1.ne')).congr_deriv
  field_simp [I.1.ne'] <;> ring

theorem residual_nondecreasing (a : ℝ) : MonotoneOn (residual a) (Ioo (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t T=>(residual_derivative T a).continuousAt.continuousWithinAt)
  · intro t T; rw [isOpen_Ioo.interior_eq] at T
    exact (residual_derivative T a).differentiableAt.differentiableWithinAt
  · intro t T; rw [isOpen_Ioo.interior_eq] at T
    rw [(residual_derivative T a).deriv]; exact sub_nonneg.mpr (support_below_radial T _)

theorem residual_limit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    Tendsto (fun s=>residual a (zeta a s)) (𝓝[>] 0) (𝓝 (finiteHalfArea a-waistCharge a*halfWidth a)) := by
  have h := (end_support_limit A).add (boundary_counter_difference A 0)
  rw [add_zero] at h; apply h.congr; intro s
  change endSupport a s+(angleCounter a s-physicalCounter a 0 s)=residual a (zeta a s)
  unfold endSupport residual physicalCounter zeta
  simp only [neg_zero,zero_mul,exp_zero]; ring

theorem residual_lower {a t : ℝ} (A : a∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) :
    finiteHalfArea a-waistCharge a*halfWidth a≤residual a t := by
  have h : Tendsto (zeta a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto (zeta a) (𝓝[>] 0) (𝓝 (zeta a 0)) := (tVelocity_is_derivative a 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zeta,sin_zero,mul_zero] using H
  apply le_of_tendsto (residual_limit A)
  filter_upwards [Ioo_mem_nhdsGT pi_pos,h.eventually_lt_const T.1] with s S L
  exact residual_nondecreasing a (zeta_interior A S) T L.le

theorem arbitrary_core_lower {a l m h : ℝ} (A : a∈Ioo (0:ℝ) 1) (O : l≤m) (P : m≤h)
    (c : MeridianCurve) (C : c.smoothOn (Icc l h)) (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) a)
    (top : c.height m=a) (w : ℝ) (W : c.logScale h-c.logScale l=2*w) :
    2*supportingAction w a≤(∫s in l..h,c.cost s)-1/c.height l-1/c.height h := by
  have Q := max_cutoff_comparison A O P c C T top
  have L := T l (left_mem_Icc.mpr (O.trans P))
  have H := T h (right_mem_Icc.mpr (O.trans P))
  have lo := residual_lower A (show c.height l∈Ioo (0:ℝ) 1 from ⟨L.1,L.2.trans_lt A.2⟩)
  have hi := residual_lower A (show c.height h∈Ioo (0:ℝ) 1 from ⟨H.1,H.2.trans_lt A.2⟩)
  unfold residual at lo hi; rw [W] at Q; unfold supportingAction; linarith

theorem through_fiber_cut_bound {a l m h w : ℝ} (A : a∈Ioo (0:ℝ) 1) (O : l≤m) (P : m≤h)
    (c : MeridianCurve) (C : c.smoothOn (Icc l h)) (T : ∀s∈Icc l h,c.height s∈Ioc (0:ℝ) a)
    (top : c.height m=a) (wp : 0<w) (W : c.logScale h-c.logScale l=2*w) :
    2*optimizedHalf w≤(∫s in l..h,c.cost s)-1/c.height l-1/c.height h :=
  (mul_le_mul_of_nonneg_left (optimized_le_support wp A) (by norm_num : (0:ℝ)≤2)).trans (arbitrary_core_lower A O P c C T top w W)

#print axioms through_fiber_cut_bound
end AdS4CFT3.AnnularRT
