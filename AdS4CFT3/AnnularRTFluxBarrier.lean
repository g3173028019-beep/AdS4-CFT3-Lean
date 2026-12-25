import AdS4CFT3.AnnularRTFiniteAction

/-!
# A flux support for arbitrary meridional velocities

The scale charge supplies a covector of unit norm for the full weighted
meridian metric. It bounds area even when both coordinates change sign
or the curve folds in t. The angular momentum term integrates to the
boundary modulus; the absolute t-velocity term pays for all rises and
falls, not just a presumed one-turn graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def meridianLength (t v w : ℝ) := sqrt (v^2+ang t*w^2)/t^2
def regWeight (t q : ℝ) := sqrt (margin t q)/sqrt (ang t)
def scaleWeight (t q : ℝ) := q*t^2/sqrt (ang t)

theorem support_unit {t q : ℝ} (T : t∈Ioo (0:ℝ) 1) (h : 0≤margin t q) :
    regWeight t q^2+scaleWeight t q^2=1 := by
  unfold regWeight scaleWeight
  rw [div_pow,div_pow,sq_sqrt h,sq_sqrt (ang_pos T).le]
  field_simp [(ang_pos T).ne']; unfold margin; ring

theorem scalar_unit_bound {a b : ℝ} (U : a^2+b^2=1) (v w : ℝ) :
    a*v+b*w≤sqrt (v^2+w^2) := by
  have E : (a*v+b*w)^2+(a*w-b*v)^2=v^2+w^2 := by
    linear_combination (norm:=ring_nf) (v^2+w^2)*U
  have S := sq_sqrt (add_nonneg (sq_nonneg v) (sq_nonneg w))
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp (by
    rw [sq_abs,S]; linarith only [E,sq_nonneg (a*w-b*v)]))

theorem meridian_flux_bound {t q : ℝ} (T : t∈Ioo (0:ℝ) 1) (h : 0≤margin t q) (v w : ℝ) :
    intercept t q* |v| +q*w≤meridianLength t v w := by
  let B := sqrt (ang t)
  have bp : 0<B := sqrt_pos.mpr (ang_pos T)
  have cb : B^2=ang t := sq_sqrt (ang_pos T).le
  have H := scalar_unit_bound (support_unit T h) |v| (B*w)
  rw [sq_abs,mul_pow,cb] at H
  apply (le_div_iff₀ (sq_pos_of_pos T.1)).mpr
  calc _ = regWeight t q* |v| +scaleWeight t q*(B*w) := by
         unfold intercept regWeight scaleWeight B; field_simp [T.1.ne',(sqrt_pos.mpr (ang_pos T)).ne'] <;> ring
       _ ≤ _ := H

theorem margin_nonneg_to_waist {a t : ℝ} (A : a∈Ioo (0:ℝ) 1) (T : t∈Icc (0:ℝ) a) :
    0≤margin t (waistCharge a) := by
  have up : (waistCharge a)^2*t^4≤(waistCharge a)^2*a^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.1 T.2 4) (sq_nonneg _)
  have down : ang a≤ang t := sub_le_sub_left (pow_le_pow_left₀ T.1 T.2 2) _
  have z := waist_turn_zero A
  unfold margin at z ⊢; linarith

theorem signed_supports {a t : ℝ} (A : a∈Ioo (0:ℝ) 1) (T : t∈Ioc (0:ℝ) a) (v w : ℝ) :
    waistCharge a*w+intercept t (waistCharge a)*v≤meridianLength t v w ∧
      waistCharge a*w-intercept t (waistCharge a)*v≤meridianLength t v w := by
  have p : 0 ≤ intercept t (waistCharge a) := div_nonneg (sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))
  have H := meridian_flux_bound (q:=waistCharge a) ⟨T.1,T.2.trans_lt A.2⟩ (margin_nonneg_to_waist A (Ioc_subset_Icc_self T)) v w
  refine ⟨?_,?_⟩
  · linarith only [H,mul_le_mul_of_nonneg_left (le_abs_self v) p]
  · linarith only [H,mul_le_mul_of_nonneg_left (neg_le_abs v) p]

theorem saturated_angular_support {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) (π/2)) :
    rawSurface a s=waistCharge a*waistSpeed a s+intercept (zeta a s) (waistCharge a)*tVelocity a s := by
  have cp := cos_pos_of_mem_Ioo ⟨by linarith only [S.1,pi_pos],S.2⟩
  have sp := sin_pos_of_pos_of_lt_pi S.1 (S.2.trans (by linarith only [pi_pos]))
  have G := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have B := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have ts := turn_margin_factor A s
  have C := sin_sq_add_cos_sq s
  unfold intercept
  rw [ts,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_pos cp,gapA_chart]
  unfold rawSurface waistCharge waistSpeed tVelocity zeta
  field_simp [sp.ne',A.1.ne',(sqrt_pos.mpr G).ne',(sqrt_pos.mpr B).ne']
  rw [sq_sqrt (ang_pos A).le,sq_sqrt G.le,sq_sqrt B.le]
  unfold gapA gapB ang
  linear_combination (norm:=ring_nf) -(1+(1-a^2)*sin s^2)*C

#print axioms signed_supports
#print axioms saturated_angular_support
end AdS4CFT3.AnnularRT
