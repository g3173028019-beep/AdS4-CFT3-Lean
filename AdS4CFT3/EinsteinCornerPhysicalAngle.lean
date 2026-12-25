import AdS4CFT3.EinsteinCornerSupportingSlopes
import Mathlib.Analysis.Convex.Deriv

/-!
# The physical all-angle corner function has strictly increasing derivative

The unique inverse opening is constructed, not postulated. Its
continuity follows from the order topology and the full convex-wedge
atlas. We need not assume smoothness of this inverse: the squeezed
finite-angle secants already determine the derivative of the actual
log coefficient. Consequently the latter is strictly decreasing and
strictly convex for 0<Ω<π in Einstein AdS₄.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.Hamilton

def turning (Ω : ℝ) := if h : Ω∈Ioo (0:ℝ) π then Classical.choose (convex_wedge_atlas h.1 h.2).exists else 0
def angleEntropy (L G Ω : ℝ) := coefficient L G (turning Ω)⁻¹

theorem turning_spec {Ω : ℝ} (h : Ω∈Ioo (0:ℝ) π) : 0<turning Ω ∧ opening (turning Ω)=Ω := by
  unfold turning; rw [dif_pos h]
  exact Classical.choose_spec (convex_wedge_atlas h.1 h.2).exists

theorem reversed_openings {u v : ℝ} (h : 0<u) (H : 0<v) : opening v<opening u ↔ u<v := by
  refine ⟨fun q=>lt_of_not_ge fun N=>?_,opening_lt h⟩
  exact q.not_ge (opening_le H N)

theorem decreasing_turn : StrictAntiOn turning (Ioo (0:ℝ) π) := by
  intro a A b B H
  apply (reversed_openings (turning_spec B).1 (turning_spec A).1).mp
  simpa only [(turning_spec A).2,(turning_spec B).2] using H

theorem turning_continuous {Ω : ℝ} (h : Ω∈Ioo (0:ℝ) π) : ContinuousAt turning Ω := by
  have W:=turning_spec h
  apply tendsto_order.mpr; constructor
  · intro a lt
    by_cases P:0<a
    · have e:=opening_lt P lt; rw [W.2] at e
      filter_upwards [isOpen_Ioo.mem_nhds h,Iio_mem_nhds e] with y Y E
      apply (reversed_openings P (turning_spec Y).1).mp
      rw [(turning_spec Y).2]; exact E
    · filter_upwards [isOpen_Ioo.mem_nhds h] with y Y using (le_of_not_gt P).trans_lt (turning_spec Y).1
  · intro b lt
    have p:=W.1.trans lt; have e:=opening_lt W.1 lt; rw [W.2] at e
    filter_upwards [isOpen_Ioo.mem_nhds h,Ioi_mem_nhds e] with y Y E
    apply (reversed_openings (turning_spec Y).1 p).mp
    rw [(turning_spec Y).2]; exact E

theorem punctured_turn {Ω : ℝ} (h : Ω∈Ioo (0:ℝ) π) :
    Tendsto turning (𝓝[≠] Ω) (𝓝[≠] turning Ω) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(turning_continuous h).continuousWithinAt.tendsto,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h)] with y N Y
  intro E; apply N
  exact (turning_spec Y).2.symm.trans ((congrArg opening E).trans (turning_spec h).2)

theorem corner_derivative (L G : ℝ) {Ω : ℝ} (h : Ω∈Ioo (0:ℝ) π) :
    HasDerivAt (angleEntropy L G) (-(L^2/(4*G))*p (turning Ω)) Ω := by
  have W:=turning_spec h
  have D:=(finite_angle_response L G W.1).comp (punctured_turn h)
  apply hasDerivAt_iff_tendsto_slope.mpr; apply D.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h)] with y Y
  change (coefficient L G (turning y)⁻¹-coefficient L G (turning Ω)⁻¹)/
    (opening (turning y)-opening (turning Ω))=slope (angleEntropy L G) Ω y
  rw [(turning_spec Y).2,W.2,slope_def_field]; rfl

theorem physical_corner_convex {L G : ℝ} (L0 : 0<L) (G0 : 0<G) :
    StrictAntiOn (angleEntropy L G) (Ioo (0:ℝ) π) ∧ StrictConvexOn ℝ (Ioo (0:ℝ) π) (angleEntropy L G) := by
  have N : 0<L^2/(4*G) := by positivity
  have C : ContinuousOn (angleEntropy L G) (Ioo (0:ℝ) π) := fun t T=>(corner_derivative L G T).continuousAt.continuousWithinAt
  have P:=strictMono_of_hasDerivAt_pos momentum_slope momentum_slope_pos
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioo ..) C ?_,StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo ..) C ?_⟩
  · intro t T; have V:=interior_subset T
    rw [(corner_derivative L G V).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos N) (momentum_pos (turning_spec V).1)
  · intro a A b B J; have ca:=interior_subset A; have cb:=interior_subset B
    rw [(corner_derivative L G ca).deriv,(corner_derivative L G cb).deriv]
    exact mul_lt_mul_of_neg_left (P (decreasing_turn ca cb J)) (neg_neg_of_pos N)

#print axioms corner_derivative
#print axioms physical_corner_convex
end AdS4CFT3.EinsteinCorner.Hamilton
