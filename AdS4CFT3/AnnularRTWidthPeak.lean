import AdS4CFT3.AnnularRTWaistChart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The annular width has a positive interior maximum

For 0<a<1 the half logarithmic boundary-radius ratio W(a) is positive.
It vanishes at each end, including the genuinely singular hemisphere
limit a→1. The speed is bounded by a sin² s, so dominated convergence
and the elementary exact sin² integral give W≤πa/4. Consequently a
fixed subcritical width has distinct shallow and deep rotational
extremals, and there is no such extremal above the maximal width.
No uniqueness of the maximal waist or concavity is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem speed_comparison {a : ℝ} (A : a∈Icc (0:ℝ) 1) (s : ℝ) :
    0≤waistSpeed a s ∧ waistSpeed a s≤a*sin s^2 := by
  refine ⟨waistSpeed_nonneg A.1 s,?_⟩
  have B : 1≤sqrt (gapB a s) := by simpa only [sqrt_one] using sqrt_le_sqrt (gapB_one A s)
  have G := sqrt_le_sqrt (gapA_dominates A s)
  have p := sqrt_nonneg (gapA a s)
  rcases p.eq_or_lt with z|pos
  · simp [waistSpeed,←z,mul_nonneg A.1 (sq_nonneg (sin s))]
  · apply (div_le_iff₀ (mul_pos pos (zero_lt_one.trans_le B))).mpr
    have e : sqrt (ang a)≤sqrt (gapA a s)*sqrt (gapB a s) :=
      G.trans (le_mul_of_one_le_right p B)
    calc a*sqrt (ang a)*sin s^2 = (a*sin s^2)*sqrt (ang a) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left e (mul_nonneg A.1 (sq_nonneg _))

theorem halfWidth_closed_bound {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : halfWidth a≤π*a/4 := by
  have I : (0:ℝ)≤π/2 := by positivity
  have C : Continuous (fun s:ℝ=>a*sin s^2) := continuous_const.mul (continuous_sin.pow 2)
  unfold halfWidth
  calc _ ≤ ∫s in 0..π/2,a*sin s^2 := intervalIntegral.integral_mono_on I ((waistSpeed_cont A).intervalIntegrable _ _)
         (C.intervalIntegrable _ _) (fun s _=>(speed_comparison (Ioo_subset_Icc_self A) s).2)
       _ = _ := by rw [intervalIntegral.integral_const_mul,integral_sin_sq]; simp; ring

theorem speed_parameter_cont {a s : ℝ} (A : a∈Icc (0:ℝ) 1) (S : s∈Ioo (0:ℝ) (π/2)) :
    ContinuousAt (fun b=>waistSpeed b s) a := by
  have cp : 0<cos s := cos_pos_of_mem_Ioo ⟨by linarith only [S.1,pi_pos],S.2⟩
  have strict : sin s^2<1 := by nlinarith only [sin_sq_add_cos_sq s,sq_pos_of_pos cp]
  have gp : 0<gapA a s := by
    unfold gapA
    have z := mul_le_mul_of_nonneg_right (pow_le_one₀ A.1 A.2 (n:=2)) (sq_nonneg (sin s)); linarith
  have bp : 0<gapB a s := zero_lt_one.trans_le (gapB_one A s)
  have ca : Continuous ang := continuous_const.sub (continuous_id.pow 2)
  have g : Continuous (fun b:ℝ=>gapA b s) := continuous_const.sub ((continuous_id.pow 2).mul continuous_const)
  have h : Continuous (fun b:ℝ=>gapB b s) := continuous_const.add (ca.mul continuous_const)
  exact ((continuous_id.mul ca.sqrt).mul continuous_const).continuousAt.div (g.sqrt.mul h.sqrt).continuousAt
    (mul_pos (sqrt_pos.mpr gp) (sqrt_pos.mpr bp)).ne'

theorem halfWidth_endpoints : halfWidth 0=0 ∧ halfWidth 1=0 := by simp [halfWidth,waistSpeed,ang]

theorem halfWidth_cont : ContinuousOn halfWidth (Icc 0 1) := by
  intro a A
  let μ := volume.restrict (Ioo (0:ℝ) (π/2))
  have rep (b : ℝ) : halfWidth b=∫s,waistSpeed b s ∂μ := by
    rw [halfWidth,intervalIntegral.integral_of_le (show (0:ℝ)≤π/2 by positivity),integral_Ioc_eq_integral_Ioo]
  have E : ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a,b∈Icc (0:ℝ) 1 := self_mem_nhdsWithin
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=waistSpeed) (f:=waistSpeed a)
    (fun _:ℝ=>(1:ℝ))
    (Eventually.of_forall (fun b=>(show Measurable (waistSpeed b) by unfold waistSpeed gapA gapB; fun_prop).aestronglyMeasurable))
    (E.mono (fun b B=>Eventually.of_forall (fun s=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (waistSpeed_nonneg B.1 s)]
      exact (speed_comparison B s).2.trans ((mul_le_of_le_one_right B.1 (sin_sq_le s)).trans B.2))))
    (by dsimp [μ]; simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s S; exact (speed_parameter_cont A S).continuousWithinAt)
  change Tendsto halfWidth _ (𝓝 (halfWidth a))
  rw [show halfWidth=(fun b=>∫s,waistSpeed b s ∂μ) from funext rep]; exact H

theorem maximum_width : ∃a∈Ioo (0:ℝ) 1,0<halfWidth a ∧ ∀b∈Icc (0:ℝ) 1,halfWidth b≤halfWidth a := by
  obtain ⟨a,A,K⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) halfWidth_cont
  have p := (halfWidth_positive (a:=1/2) (by constructor <;> norm_num)).trans_le (K (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num))
  have a0 : a≠0 := by intro e; rw [e,halfWidth_endpoints.1] at p; exact (lt_irrefl _ p)
  have a1 : a≠1 := by intro e; rw [e,halfWidth_endpoints.2] at p; exact (lt_irrefl _ p)
  exact ⟨a,⟨A.1.lt_of_ne a0.symm,A.2.lt_of_ne a1⟩,p,K⟩

theorem two_waists_below_peak {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) (wp : 0<w) (wm : w<halfWidth a) :
    ∃b∈Ioo (0:ℝ) a,∃c∈Ioo a 1,halfWidth b=w ∧ halfWidth c=w := by
  have B : Icc (0:ℝ) a⊆Icc (0:ℝ) 1 := Icc_subset_Icc_right A.2.le
  have C : Icc a (1:ℝ)⊆Icc (0:ℝ) 1 := Icc_subset_Icc_left A.1.le
  obtain ⟨b,J,U⟩ := intermediate_value_Icc A.1.le (halfWidth_cont.mono B)
    (show w∈Icc (halfWidth 0) (halfWidth a) from ⟨halfWidth_endpoints.1.trans_le wp.le,wm.le⟩)
  obtain ⟨c,K,V⟩ := intermediate_value_Icc' A.2.le (halfWidth_cont.mono C)
    (show w∈Icc (halfWidth 1) (halfWidth a) from ⟨halfWidth_endpoints.2.trans_le wp.le,wm.le⟩)
  have b0 : 0≠b := by rintro rfl; exact wp.ne (halfWidth_endpoints.1.symm.trans U)
  have ba : b≠a := by rintro rfl; exact wm.ne U.symm
  have ac : a≠c := by rintro rfl; exact wm.ne V.symm
  have c1 : c≠1 := by rintro rfl; exact wp.ne (halfWidth_endpoints.2.symm.trans V)
  exact ⟨b,⟨J.1.lt_of_ne b0,J.2.lt_of_ne ba⟩,c,⟨K.1.lt_of_ne ac,K.2.lt_of_ne c1⟩,U,V⟩

#print axioms two_waists_below_peak
end AdS4CFT3.AnnularRT
