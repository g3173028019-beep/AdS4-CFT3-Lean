import AdS4CFT3.AnnularRTFoldedMeridian
import AdS4CFT3.AnnularRTPhysicalSubtraction

/-!
# Finite part of the integrated calibration

The reference solution saturates the charged support. Matching the exact
primitive on a *finite* angular segment fixes both its divergent piece
and its additive constant. Both ends of a competitor can consequently
approach their cutoffs at independent rates.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem raw_cont_interior {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : ContinuousOn (rawSurface a) (Ioo (0:ℝ) π) := by
  have g : Continuous (gapA a) := continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))
  have b : Continuous (gapB a) := continuous_const.add (continuous_const.mul (continuous_sin.pow 2))
  apply g.sqrt.continuousOn.div ((continuousOn_const.mul (continuous_sin.continuousOn.pow 2)).mul b.sqrt.continuousOn)
  intro s S; exact (mul_pos (mul_pos A.1 (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi S.1 S.2)))
    (sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)))).ne'

theorem reference_calibrated_integral {a l : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) :
    chargePrimitive (waistCharge a) a-chargePrimitive (waistCharge a) (zeta a l) =
      branchIntegral a l-waistCharge a*(halfWidth a-profile a 0 l) := by
  let q := waistCharge a
  let f := fun s=>q*profile a 0 s+chargePrimitive q (zeta a s)
  have F (s : ℝ) (S : s∈Icc l (π/2)) : HasDerivAt f
      (q*waistSpeed a s+intercept (zeta a s) q*tVelocity a s) s :=
    ((profile_d A 0 s).const_mul q).fun_add ((primitive_d (zeta_interior A (cutoff_domain L S)) q).comp s (tVelocity_is_derivative a s))
  have K : IntervalIntegrable (rawSurface a) volume l (π/2) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le L.2]; exact (raw_cont_interior A).mono (fun _ hs=>cutoff_domain L hs)
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le L.2
    (fun s S=>(F s S).continuousAt.continuousWithinAt) (fun s S=>by
      rw [saturated_angular_support A (show s∈Ioo (0:ℝ) (π/2) from ⟨L.1.trans S.1,S.2⟩)]
      exact F s (Ioo_subset_Icc_self S)) K
  change branchIntegral a l=f (π/2)-f l at J
  simp only [f,zeta,sin_pi_div_two,mul_one,(boundary_scale_and_waist a 0).2,zero_add,q] at J
  unfold zeta; linarith

def endSupport (a l : ℝ) := chargePrimitive (waistCharge a) a-chargePrimitive (waistCharge a) (zeta a l)-angleCounter a l

theorem end_support_limit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    Tendsto (endSupport a) (𝓝[>] (0:ℝ)) (𝓝 (finiteHalfArea a-waistCharge a*halfWidth a)) := by
  have W : Tendsto (profile a 0) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (profile a 0) (𝓝[>] 0) (𝓝 (profile a 0 0)) := (profile_d A 0 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [(boundary_scale_and_waist a 0).1] using z
  have X : Tendsto (fun l=>halfWidth a-profile a 0 l) (𝓝[>] (0:ℝ)) (𝓝 (halfWidth a-0)) := tendsto_const_nhds.sub W
  have Z := (finite_half_limit A).sub (X.const_mul (waistCharge a))
  simp only [sub_zero] at Z
  apply Z.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)] with l L
  unfold endSupport; rw [reference_calibrated_integral A (Ioo_subset_Ioc_self L)]; ring

#print axioms reference_calibrated_integral
#print axioms end_support_limit
end AdS4CFT3.AnnularRT
