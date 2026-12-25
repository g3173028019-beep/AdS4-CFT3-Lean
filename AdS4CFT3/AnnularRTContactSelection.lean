import AdS4CFT3.AnnularRTStripContact
import AdS4CFT3.AnnularRTMutualInformation

/-!
# Selecting the physical saddle in the near-contact limit

Branchwise planar-strip asymptotics cannot be substituted into the
optimal area without showing the minimizer follows the shallow end.
A cheap IVT saddle forces *every* minimizing waist to be O(w), without
choosing or asserting a globally unique root of W(a)=w. This upgrades
the strip coefficient to one for the physical optimized mutual information.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem thin_trial {w : ℝ} (wp : 0<w) (sm : w≤π/18) :
    ∃b∈Ioc (0:ℝ) (1/3),halfWidth b=w := by
  have lo : halfWidth 0≤w := halfWidth_endpoints.1.trans_le wp.le
  obtain ⟨b,B,E⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/3)
    (halfWidth_cont.mono (Icc_subset_Icc_right (by norm_num : (1/3:ℝ)≤1)))
    (show w∈Icc (halfWidth 0) (halfWidth (1/3)) from ⟨lo,sm.trans halfWidth_one_third⟩)
  exact ⟨b,⟨B.1.lt_of_ne (by rintro rfl; exact wp.ne (halfWidth_endpoints.1.symm.trans E)),B.2⟩,E⟩

theorem shallow_width_controls_waist {a : ℝ} (A : a∈Ioc (0:ℝ) (1/3)) :
    a≤8*halfWidth a := by
  have I : a∈Ioo (0:ℝ) 1 := ⟨A.1,by linarith only [A.2]⟩
  have t : 1/2≤sqrt (ang a) := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (ang_pos I).le]; unfold ang
    nlinarith only [A.1,A.2,mul_nonneg A.1.le (sub_nonneg.mpr A.2)]
  have d : sqrt 2≤2 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have p : a/4≤a*sqrt (ang a)/sqrt 2 := by
    apply (le_div_iff₀ (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    linarith only [mul_le_mul_of_nonneg_left d (show 0≤a/4 by linarith only [A.1]),
      mul_le_mul_of_nonneg_left t A.1.le]
  have low := halfWidth_lower I
  have c : (1/2:ℝ)≤π/4 := by linarith only [pi_gt_three]
  nlinarith only [low,mul_le_mul p c (by norm_num) (div_nonneg (mul_nonneg A.1.le (sqrt_nonneg _)) (sqrt_nonneg _))]

theorem simple_trial_action {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : finiteHalfArea a≤ -(1/(4*a)) := by
  have T := connected_area_upper A
  have P : 0<2+sqrt 2 := by positivity
  have C : sqrt 2≤2 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have A' : a≠0 := A.1.ne'
  have B : (-π/(a*(2+sqrt 2)))/2≤ -(1/(4*a)) := by
    field_simp [A.1,P]
    nlinarith only [mul_le_mul_of_nonneg_left C A.1.le,mul_lt_mul_of_pos_right pi_gt_three A.1,A.1]
  unfold connectedArea at T; linarith only [T,B]

theorem contact_forces_divergence {w : ℝ} (wp : 0<w) (sm : w≤π/18) :
    optimizedHalf w≤ -(1/(32*w)) := by
  obtain ⟨b,B,fit⟩ := thin_trial wp sm
  have I : b∈Ioo (0:ℝ) 1 := ⟨B.1,by linarith only [B.2]⟩
  have h := optimized_le_support wp I; rw [support_on_matching_waist fit] at h
  have bsmall := shallow_width_controls_waist B
  rw [fit] at bsmall
  refine h.trans ((simple_trial_action I).trans (neg_le_neg ?_))
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) B.1) (by linarith only [bsmall])

theorem matched_minimizer_waist_bound {a w : ℝ} (M : MinimizingWaist w a) (wp : 0<w)
    (sm : w≤π/18) (value : finiteHalfArea a=optimizedHalf w) : a≤32*w := by
  have L := finite_half_hemisphere_bound M.1
  have H := contact_forces_divergence wp sm; rw [←value] at H
  have ord : 1/(32*w)≤1/a := by linarith only [L,H]
  simpa only [one_mul] using (div_le_div_iff₀ (by positivity : 0<32*w) M.1.1).mp ord

def contactWaist (w : ℝ) := if h : 0<w ∧ w<criticalModulus then selectedWaist w h else 0

theorem selected_waist_vanishes : Tendsto contactWaist (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have E : ∀ᶠ w in 𝓝[>] (0:ℝ),0<contactWaist w ∧ contactWaist w≤32*w := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/18 by positivity)] with w W
    have H := And.intro W.1 (W.2.trans winning_interval.1)
    rw [contactWaist,dite_eq_left H]
    exact ⟨(select_spec H).1.1.1,matched_minimizer_waist_bound (select_spec H).1 W.1 W.2.le (optimized_below H).symm⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨squeeze_zero' (E.mono (fun _ h=>h.1.le)) (E.mono (fun _ h=>h.2)) ?_,E.mono (fun _ h=>h.1)⟩
  simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul 32

theorem optimized_near_contact :
    Tendsto (fun w=>w*optimizedHalf w) (𝓝[>] (0:ℝ)) (𝓝 (-(stripReferenceIntegral^2))) := by
  apply (width_action_product_shallow.comp selected_waist_vanishes).congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0<criticalModulus from (show (0:ℝ)<π/18 by positivity).trans winning_interval.1)]
    with w W
  have H : 0<w ∧ w<criticalModulus := W
  change halfWidth (contactWaist w)*finiteHalfArea (contactWaist w)=w*optimizedHalf w
  rw [contactWaist,dite_eq_left H,(select_spec H).1.2.1,optimized_below H]

theorem mutual_near_contact (L G : ℝ) :
    Tendsto (fun w=>w*diskMutual L G w) (𝓝[>] (0:ℝ)) (𝓝 (rtScale L G*stripReferenceIntegral^2)) := by
  have Z : Tendsto (fun w:ℝ=>w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have H := (Z.neg.sub optimized_near_contact).const_mul (rtScale L G)
  simp only [neg_zero,sub_neg_eq_add,zero_add] at H
  apply H.congr; intro w; unfold diskMutual; ring

#print axioms optimized_near_contact
#print axioms mutual_near_contact
end AdS4CFT3.AnnularRT
