import AdS4CFT3.AnnularRTStationaryMinimum

/-!
# Coexistence is attained at the critical annulus modulus

The critical support cannot live at the unphysical endpoint of the waist
interval. Compactness of the actual width/area curve proves that a
connected saddle with exactly the two-cap area occurs at the proven
transition. This is not an assumed crossing of two plotted functions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem finite_area_continuous_on_cut {k : ℝ} (kp : 0<k) : ContinuousOn finiteHalfArea (Icc k 1) := by
  intro x X; rcases lt_or_eq_of_le X.2 with h|e
  · exact (action_waist_derivative ⟨kp.trans_le X.1,h⟩).continuousAt.continuousWithinAt
  · subst x
    have J : ContinuousWithinAt finiteHalfArea (Iic (1:ℝ)) 1 := by
      rw [←insert_Iio,continuousWithinAt_insert_self]
      change Tendsto finiteHalfArea (𝓝[<] (1:ℝ)) (𝓝 (finiteHalfArea 1)); rw [hemisphere_endpoint_action]; exact deep_action_limit
    exact J.mono (fun _ h=>h.2)

def saddleGraph : Set (ℝ×ℝ) := (fun a=>(halfWidth a,finiteHalfArea a)) '' Icc (1/9:ℝ) 1
def capSublevelWidths : Set ℝ := Prod.fst '' (saddleGraph ∩ {p:ℝ×ℝ| p.2≤ -1})

theorem cap_sublevel_compact : IsCompact capSublevelWidths := by
  have k : (0:ℝ)≤1/9 := by norm_num
  have h : ContinuousOn halfWidth (Icc (1/9:ℝ) 1) := halfWidth_cont.mono (Icc_subset_Icc_left k)
  have G : IsCompact saddleGraph := isCompact_Icc.image_of_continuousOn (h.prodMk (finite_area_continuous_on_cut (by norm_num)))
  have P : IsClosed {p:ℝ×ℝ| p.2≤ -1} := isClosed_le continuous_snd continuous_const
  exact (G.inter_right P).image continuous_fst

theorem wins_away_from_zero_have_compact_witness {w : ℝ} (lo : π/18<w) (hi : w<criticalModulus) : w∈capSublevelWidths := by
  have wp : 0<w := (show (0:ℝ)<π/18 by positivity).trans lo
  obtain ⟨a,M,low⟩ := actual_minimizing_catenoid wp hi
  have W := halfWidth_closed_bound M.1
  have bound : (1/9:ℝ)≤a := by
    by_contra! n; rw [M.2.1] at W
    nlinarith only [W,lo,mul_lt_mul_of_pos_left n pi_pos,pi_pos]
  unfold capSublevelWidths
  refine ⟨(halfWidth a,finiteHalfArea a),⟨⟨a,⟨bound,M.1.2.le⟩,rfl⟩,?_⟩,M.2.1⟩
  unfold connectedArea at low; change finiteHalfArea a≤ -1; linarith

theorem critical_saddle_coexists :
    ∃a:ℝ,MinimizingWaist criticalModulus a ∧ connectedArea a= -2 := by
  have reach : criticalModulus∈closure (Ioo (π/18) criticalModulus) := by
    rw [closure_Ioo winning_interval.1.ne]; exact ⟨winning_interval.1.le,le_rfl⟩
  have contained : Ioo (π/18) criticalModulus⊆capSublevelWidths :=
    fun _ h=>wins_away_from_zero_have_compact_witness h.1 h.2
  obtain ⟨p,⟨⟨a,A,e⟩,hp⟩,W⟩ := closure_minimal contained cap_sublevel_compact.isClosed reach
  subst p
  change halfWidth a=criticalModulus at W
  change finiteHalfArea a≤ -1 at hp
  have cp : 0<criticalModulus := (show (0:ℝ)<π/18 by positivity).trans winning_interval.1
  have ai : a∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/9).trans_le A.1,A.2.lt_of_ne (by
    rintro rfl; rw [halfWidth_endpoints.2] at W; exact cp.ne W)⟩
  have val := no_negative_support_at_or_above le_rfl a ai
  rw [support_on_matching_waist W] at val
  have eq : finiteHalfArea a= -1 := le_antisymm hp val
  refine ⟨a,⟨ai,W,?_⟩,by simp [connectedArea,eq]⟩
  intro t T; rw [eq]; exact no_negative_support_at_or_above le_rfl t T

theorem winning_phase_first_order :
    (∀w:ℝ,0<w→w<criticalModulus→∃a,MinimizingWaist w a ∧ connectedArea a< -2) ∧
    (∃a:ℝ,MinimizingWaist criticalModulus a ∧ connectedArea a= -2) ∧
    (∀w:ℝ,criticalModulus<w→∀a∈Ioo (0:ℝ) 1,halfWidth a=w→ -2≤connectedArea a) := by
  refine ⟨fun _ p h=>actual_minimizing_catenoid p h,critical_saddle_coexists,?_⟩
  intro w h a A H; have q := no_negative_support_at_or_above h.le a A
  rw [support_on_matching_waist H] at q; unfold connectedArea; linarith

#print axioms critical_saddle_coexists
#print axioms winning_phase_first_order
end AdS4CFT3.AnnularRT
