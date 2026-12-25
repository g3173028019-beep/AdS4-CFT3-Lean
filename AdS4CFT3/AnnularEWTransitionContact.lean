import AdS4CFT3.AnnularEWReflectedEntropy

/-!
# Finite jump and the short-distance reflected-entropy coefficient

At coexistence the connected and disconnected saddle values differ.
The connected value stays uniformly positive up to the transition:
this is stronger than positivity at one chosen saddle. The short-gap
coefficient for any selected minimizing tube instead follows from
the already-proved shallow-branch limit and the geometric cross cut.
No uniqueness of minimizing waists or limit at the transition is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

theorem critical_positive : 0<criticalModulus :=
  (show (0:ℝ)<π/18 by positivity).trans winning_interval.1

/-- True for all stationary tubes of non-small width, not just the
selected minimizer. A single bound applies without tracking branches. -/
theorem all_waists_separated {b : ℝ} (bp : 0<b) :
    ∃δ>0,∀a∈Ioo (0:ℝ) 1,b≤halfWidth a → δ≤1/a-1 := by
  obtain ⟨δ,dp,H⟩ := (Metric.continuousWithinAt_iff.mp
    (halfWidth_cont 1 (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩))) b bp
  refine ⟨δ,dp,?_⟩; intro a A W
  have away : δ≤1-a := by
    by_contra! h
    have Z := H (Ioo_subset_Icc_self A) (show dist a 1<δ by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr A.2)]; linarith only [h])
    rw [halfWidth_endpoints.2,Real.dist_eq,sub_zero,abs_of_pos (halfWidth_positive A)] at Z
    exact W.not_gt Z
  have R := mul_le_of_le_one_right (sub_nonneg.mpr A.2.le) A.2.le
  have h : 1-a≤(1-a)/a := (le_div_iff₀ A.1).mpr (by linarith only [R])
  have E : (1-a)/a=1/a-1 := by field_simp [A.1.ne'] <;> ring
  exact away.trans (h.trans_eq E)

theorem pretransition_uniform_gap {L G : ℝ} (lp : 0<L) (gp : 0<G) :
    ∃K>0,∀w∈Ioo (criticalModulus/2) criticalModulus,∀x∈reflectedSpectrum L G w,K≤x := by
  obtain ⟨δ,dp,D⟩ := all_waists_separated (half_pos critical_positive)
  refine ⟨rtScale L G*δ,mul_pos (rt_scale_positive lp gp) dp,?_⟩
  intro w W x X
  rcases X with ⟨high,_⟩|⟨a,M,_,rfl⟩
  · exact (W.2.not_ge high).elim
  · rw [entropy_scale]
    exact mul_le_mul_of_nonneg_left (D a M.1 (M.2.1.symm ▸ W.1.le)) (rt_scale_positive lp gp).le

/-- The selected branch convention assigns the disconnected saddle at
equality only; reflectedSpectrum keeps both actual values. -/
def measuredReflected (L G w : ℝ) := if h : 0<w ∧ w<criticalModulus then reflected L G (selectedWaist w h) else 0

theorem measured_below {L G w : ℝ} (h : 0<w ∧ w<criticalModulus) :
    measuredReflected L G w=reflected L G (selectedWaist w h) := dite_eq_left h

theorem measured_above {L G w : ℝ} (h : criticalModulus≤w) :
    measuredReflected L G w=0 := dite_eq_right (fun H=>H.2.not_ge h)

theorem reflected_near_contact (L G : ℝ) :
    Tendsto (fun w=>w*measuredReflected L G w) (𝓝[>] (0:ℝ)) (𝓝 (rtScale L G*stripReferenceIntegral)) := by
  have W := shallow_width_limit.comp selected_waist_vanishes
  have Z : Tendsto (fun w:ℝ=>w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have J := (W.sub Z).const_mul (rtScale L G)
  rw [sub_zero,strip_constant_is_planar_integral] at J
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsGT critical_positive] with w H
  have wp : 0<w ∧ w<criticalModulus := H
  change _*(halfWidth (contactWaist w)/contactWaist w-w)=_
  rw [contactWaist,dite_eq_left wp,(select_spec wp).1.2.1,measured_below wp,entropy_scale]; ring

theorem mutual_reflected_ratio {L G : ℝ} (lp : 0<L) (gp : 0<G) :
    Tendsto (fun w=>diskMutual L G w/measuredReflected L G w) (𝓝[>] (0:ℝ)) (𝓝 stripReferenceIntegral) := by
  have dp := mul_pos (rt_scale_positive lp gp) strip_reference_positive
  have J := (mutual_near_contact L G).div (reflected_near_contact L G) dp.ne'
  have E : rtScale L G*stripReferenceIntegral^2/(rtScale L G*stripReferenceIntegral)=stripReferenceIntegral := by
    field_simp [(rt_scale_positive lp gp).ne',strip_reference_positive.ne']
  rw [E] at J
  apply J.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w W
  exact mul_div_mul_left _ _ (show 0<w from W).ne'

theorem reflected_physical_gap {r R : ℝ} (rp : 0<r) (Rp : 0<R) (L G : ℝ) :
    Tendsto (fun w=>sqrt (edgeGap r R w/contactLength r R)*measuredReflected L G w) (𝓝[>] (0:ℝ))
      (𝓝 (rtScale L G*stripReferenceIntegral)) := by
  have K := (edge_factor_asymptotic rp Rp).mul (reflected_near_contact L G)
  rw [one_mul] at K
  apply K.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w W
  field_simp [(show 0<w from W).ne']

#print axioms pretransition_uniform_gap
#print axioms reflected_physical_gap
#print axioms mutual_reflected_ratio
end AdS4CFT3.AnnularRT.Wedge
