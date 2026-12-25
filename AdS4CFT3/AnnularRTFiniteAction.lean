import AdS4CFT3.AnnularRTOnShellDensity

/-!
# Renormalizing each annular end in its own cutoff parameter

Both regulated branches admit the same finite density once the pure
angular divergence is removed. This module performs the subtraction by
the fundamental theorem of calculus, and computes the constant in its
primitive at the physical turning point. The two ends need not use the
same angular cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def angleCounter (a s : ℝ) := cos s/(a*sin s)
def branchIntegral (a l : ℝ) := ∫s in l..π/2,rawSurface a s
def finiteHalfArea (a : ℝ) := ∫s in 0..π/2,finiteSurface a s
def connectedArea (a : ℝ) := 2*finiteHalfArea a

theorem angleCounter_deriv {a s : ℝ} (ap : 0<a) (S : s∈Ioo (0:ℝ) π) :
    HasDerivAt (angleCounter a) (-(1/(a*sin s^2))) s := by
  have sp := sin_pos_of_pos_of_lt_pi S.1 S.2
  apply ((hasDerivAt_cos s).div ((hasDerivAt_sin s).const_mul a) (mul_pos ap sp).ne').congr_deriv
  field_simp [sp.ne',ap.ne']; linear_combination -(sin_sq_add_cos_sq s)

theorem cutoff_domain {l s : ℝ} (L : l∈Ioc (0:ℝ) (π/2)) (h : s∈Icc l (π/2)) : s∈Ioo (0:ℝ) π :=
  ⟨L.1.trans_le h.1,h.2.trans_lt (by linarith only [pi_pos])⟩

theorem renormalized_half_action {a l : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) :
    branchIntegral a l-angleCounter a l=∫s in l..π/2,finiteSurface a s := by
  let G := fun s:ℝ=>1/(a*sin s^2)
  have K : ContinuousOn G (uIcc l (π/2)) := by
    rw [uIcc_of_le L.2]
    apply continuousOn_const.div (continuousOn_const.mul (continuous_sin.continuousOn.pow 2))
    intro s I; exact (mul_pos A.1 (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (cutoff_domain L I).1 (cutoff_domain L I).2))).ne'
  have J : (∫s in l..π/2,G s)=angleCounter a l := by
    have P := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s=> -(angleCounter a s)) (fun s I=>by
      rw [uIcc_of_le L.2] at I
      simpa only [G,neg_neg] using (angleCounter_deriv A.1 (cutoff_domain L I)).fun_neg) K.intervalIntegrable
    simpa only [angleCounter,cos_pi_div_two,zero_div,neg_zero,zero_sub,neg_neg] using P
  have neg : (∫s in l..π/2,rawSurface a s)=(∫s in l..π/2,finiteSurface a s+G s) := by
    apply intervalIntegral.integral_congr; intro s I
    rw [uIcc_of_le L.2] at I
    have q := renormalized_integrand A (cutoff_domain L I)
    change rawSurface a s=finiteSurface a s+1/(a*sin s^2); linarith
  unfold branchIntegral; rw [neg,intervalIntegral.integral_add ((finiteSurface_cont A).intervalIntegrable _ _) K.intervalIntegrable,J]; ring

theorem raw_reflection (a s : ℝ) : rawSurface a (π-s)=rawSurface a s := by simp [rawSurface,gapA,gapB,sin_pi_sub]

theorem physical_integral_halves {a l h : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) (H : h∈Ioc (0:ℝ) (π/2)) (u : ℝ) :
    (∫s in l..π-h,actualDensity a u s)=branchIntegral a l+branchIntegral a h := by
  have S : l≤π-h := by linarith only [L.2,H.2]
  have E : (∫s in l..π-h,actualDensity a u s)=∫s in l..π-h,rawSurface a s := by
    apply intervalIntegral.integral_congr; intro s I
    rw [uIcc_of_le S] at I
    exact actual_area_density A ⟨L.1.trans_le I.1,by linarith only [I.2,H.1]⟩ u
  have integ (x y : ℝ) (x0 : 0<x) (xy : x≤y) (yp : y<π) : IntervalIntegrable (rawSurface a) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le xy]
    have g : Continuous (gapA a) := continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))
    have b : Continuous (gapB a) := continuous_const.add (continuous_const.mul (continuous_sin.pow 2))
    apply g.sqrt.continuousOn.div (continuousOn_const.mul (continuous_sin.continuousOn.pow 2) |>.mul b.sqrt.continuousOn)
    intro s I
    exact (mul_pos (mul_pos A.1 (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (x0.trans_le I.1) (I.2.trans_lt yp))))
      (sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)))).ne'
  have J := intervalIntegral.integral_comp_sub_left (a:=h) (b:=π/2) (rawSurface a) π
  simp only [raw_reflection,show π-π/2=π/2 by ring] at J
  rw [E,←intervalIntegral.integral_add_adjacent_intervals (integ _ _ L.1 L.2 (by linarith only [pi_pos]))
    (integ _ _ (by positivity) (by linarith only [H.2]) (by linarith only [H.1])),←J]
  rfl

theorem finite_half_limit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    Tendsto (fun l=>branchIntegral a l-angleCounter a l) (𝓝[>] (0:ℝ)) (𝓝 (finiteHalfArea a)) := by
  have C := finiteSurface_cont A
  have D := (intervalIntegral.integral_hasDerivAt_left (C.intervalIntegrable 0 (π/2) (μ:=volume))
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).continuousAt.tendsto
  apply (D.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)] with l L
  exact (renormalized_half_action A (Ioo_subset_Ioc_self L)).symm

#print axioms physical_integral_halves
#print axioms finite_half_limit
end AdS4CFT3.AnnularRT
