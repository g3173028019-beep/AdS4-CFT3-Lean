import AdS4CFT3.AnnularRTHamiltonJacobi
import AdS4CFT3.AnnularRTPhaseThreshold

/-!
# The winning variational phase contains an actual minimizing catenoid

At fixed boundary modulus, minimize the charged support as a function of
the waist sine. Below the hemisphere action this minimum cannot escape
to either end. The exact Hamilton–Jacobi law forces the minimizing waist
to realize the *prescribed boundary circles*. Its reference curve then
saturates the lower estimate, so the geometric minimizer is not merely
a lower support or an abstract variational certificate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def MinimizingWaist (w a : ℝ) : Prop :=
  a∈Ioo (0:ℝ) 1 ∧ halfWidth a=w ∧ ∀t∈Ioo (0:ℝ) 1,finiteHalfArea a≤supportingAction w t

theorem support_on_matching_waist {w a : ℝ} (matchWidth : halfWidth a=w) :
    supportingAction w a=finiteHalfArea a := by simp [supportingAction,matchWidth]

theorem support_continuous_on_cut {k : ℝ} (kp : 0<k) (w : ℝ) : ContinuousOn (supportingAction w) (Icc k 1) := by
  intro x X
  rcases lt_or_eq_of_le X.2 with h|e
  · exact (support_action_d ⟨kp.trans_le X.1,h⟩ w).continuousAt.continuousWithinAt
  · subst x
    have atDeep : ContinuousWithinAt (supportingAction w) (Iic (1:ℝ)) 1 := by
      rw [←insert_Iio,continuousWithinAt_insert_self]; exact support_continuous_deep w
    exact atDeep.mono (fun _ h=>h.2)

theorem negative_support_minimizer {w a : ℝ} (wp : 0<w) (A : a∈Ioo (0:ℝ) 1) (low : supportingAction w a< -1) :
    ∃b:ℝ,MinimizingWaist w b ∧ finiteHalfArea b≤supportingAction w a := by
  obtain ⟨u,up,U⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (rising_shallow_at_fixed_width wp)
  let k := min u (a/2)
  have kp : 0<k := lt_min up (half_pos A.1)
  have ku : k≤u := min_le_left _ _
  have ka : k<a := (min_le_right _ _).trans_lt (half_lt_self A.1)
  have wk : 0≤supportingAction w k := U ⟨kp,ku⟩
  have inA : a∈Icc k 1 := ⟨ka.le,A.2.le⟩
  obtain ⟨b,B,M⟩ := isCompact_Icc.exists_isMinOn ⟨a,inA⟩ (support_continuous_on_cut kp w)
  have val : supportingAction w b≤supportingAction w a := M inA
  have deep := supporting_deep w
  have kl : k<b := B.1.lt_of_ne (by intro e; rw [←e] at val; linarith only [wk,low,val])
  have bl : b<1 := B.2.lt_of_ne (by intro e; rw [e,deep] at val; linarith only [low,val])
  have BI := show b∈Ioo (0:ℝ) 1 from ⟨kp.trans kl,bl⟩
  have minLoc := M.isLocalMin (Icc_mem_nhds kl bl)
  have C := (stationary_support_iff BI w).mp minLoc.deriv_eq_zero
  have sat := support_on_matching_waist C
  refine ⟨b,⟨BI,C,?_⟩,sat ▸ val⟩
  intro t T
  rcases le_or_gt k t with inK|out
  · rw [←sat]; exact M (show t∈Icc k 1 from ⟨inK,T.2.le⟩)
  · have h : 0≤supportingAction w t := U ⟨T.1,out.le.trans ku⟩
    linarith only [h,low,val,sat]

theorem win_has_negative_support {w : ℝ} (W : robustWin w) :
    ∃a∈Ioo (0:ℝ) 1,supportingAction w a< -1 := by
  obtain ⟨_,a,A,c,D,U,ε,ep,win⟩ := W
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ),supportSum a c D δ≤ -2-ε := by
    filter_upwards [U.1,win] with δ g v; exact (regulated_support A c D g).trans v
  have Q := le_of_tendsto (supportSum_tends A U) h
  refine ⟨a,A,?_⟩; unfold supportingAction; linarith

theorem actual_minimizing_catenoid {w : ℝ} (wp : 0<w) (below : w<criticalModulus) :
    ∃a:ℝ,MinimizingWaist w a ∧ connectedArea a< -2 := by
  have W := (winning_interval.2.2 w).mpr ⟨wp,below⟩
  obtain ⟨t,T,small⟩ := win_has_negative_support W
  obtain ⟨a,M,H⟩ := negative_support_minimizer wp T small
  exact ⟨a,M,by unfold connectedArea; linarith⟩

theorem strict_saddle_iff_below {w : ℝ} (wp : 0<w) :
    (∃a∈Ioo (0:ℝ) 1,halfWidth a=w ∧ connectedArea a< -2) ↔ w<criticalModulus := by
  constructor
  · rintro ⟨a,A,v,low⟩
    have H : robustWin w := ⟨wp,a,A,referenceCurve a,referenceCuts,v ▸ reference_approaches A,(finite_strict_iff (reference_ren_limit A)).mp low⟩
    exact ((winning_interval.2.2 w).mp H).2
  · intro w; obtain ⟨a,M,h⟩ := actual_minimizing_catenoid wp w
    exact ⟨a,M.1,M.2.1,h⟩

theorem no_negative_support_at_or_above {w : ℝ} (high : criticalModulus≤w) (a : ℝ) (A : a∈Ioo (0:ℝ) 1) :
    -1≤supportingAction w a := by
  have wp : 0<w := ((show (0:ℝ)<π/18 by positivity).trans winning_interval.1).trans_le high
  by_contra! low
  obtain ⟨b,M,H⟩ := negative_support_minimizer wp A low
  have wlow := (strict_saddle_iff_below wp).mp ⟨b,M.1,M.2.1,by unfold connectedArea; linarith⟩
  exact high.not_gt wlow

#print axioms actual_minimizing_catenoid
#print axioms strict_saddle_iff_below
end AdS4CFT3.AnnularRT
