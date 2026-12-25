import AdS4CFT3.AnnularEWSectionMinimum
import AdS4CFT3.AnnularRTDiskContactLaw

/-!
# Classical reflected entropy of the two-disk entanglement wedge

The dictionary S_R=2E_W at leading holographic order is an input here,
not a finite-G quantum identity. The factors of two and G are fixed
from actual E_W=(least proper area)/(4G); area Gram above is in units
of L². No equality with entanglement of purification is assumed.
The disconnected wedge admits the empty separating section.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def wedgeEntropy (L G a : ℝ) := L^2*(2*π*(1/a-1))/(4*G)
def reflected (L G a : ℝ) := 2*wedgeEntropy L G a

theorem entropy_scale (L G a : ℝ) : reflected L G a=rtScale L G*(1/a-1) := by
  unfold reflected wedgeEntropy rtScale
  by_cases h : G=0
  · simp [h]
  · field_simp; ring

theorem wedge_entropy_from_chart {a L G : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) (gp : 0<G) :
    IsLeast ((fun x:ℝ=>L^2*x/(4*G)) '' sectionSpectrum a u) (wedgeEntropy L G a) := by
  have H := connected_section_minimum A u
  refine ⟨⟨_,H.1,rfl⟩,?_⟩
  rintro _ ⟨x,X,rfl⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H.2 X) (sq_nonneg L)) (by positivity)

theorem reflected_positive {a L G : ℝ} (A : a∈Ioo (0:ℝ) 1) (lp : 0<L) (gp : 0<G) :
    0<reflected L G a := by
  rw [entropy_scale]; exact mul_pos (rt_scale_positive lp gp) (sub_pos.mpr (one_lt_one_div A.1 A.2))

/-- The area comparison against a hemisphere cap is strict on a
nondegenerate tube. It is already strict at the turning circle and
the finite area densities are continuous there. -/
theorem strict_waist_area {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : -(1/a)<finiteHalfArea a := by
  let q := π/2
  have qpos : 0<q := by dsimp [q]; positivity
  have cap : ContinuousOn capWeight (Icc (0:ℝ) q) := by
    apply continuousOn_const.div (continuousOn_const.add continuous_cos.continuousOn)
    intro s S; change 1+cos s≠0; linarith only [quarter_cos S]
  have B : 1≤sqrt (gapB a q) := by simpa only [sqrt_one] using sqrt_le_sqrt (gapB_one (Ioo_subset_Icc_self A) q)
  have Z : 0<sqrt (gapA a q) := sqrt_pos.mpr ((ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) q))
  have H : 1<sqrt (gapA a q)+sqrt (gapB a q) := by linarith
  have big : 1<sqrt (gapB a q)*(sqrt (gapA a q)+sqrt (gapB a q)) :=
    H.trans_le (le_mul_of_one_le_left (by positivity) B)
  have den : a<a*sqrt (gapB a q)*(sqrt (gapA a q)+sqrt (gapB a q)) := by
    simpa only [mul_one,mul_assoc] using mul_lt_mul_of_pos_left big A.1
  have D : -(capWeight q/a)<finiteSurface a q := by
    have E : capWeight q=1 := by simp [capWeight,q]
    rw [E,finiteSurface,neg_div,neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt A.1 den
  have J := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt qpos
    (cap.div_const a).neg (finiteSurface_cont A).continuousOn
    (fun s S=>cap_dominates_density A (Ioc_subset_Icc_self S)) ⟨q,⟨qpos.le,le_rfl⟩,D⟩
  change (∫s in (0:ℝ)..q,-(capWeight s/a)) < (∫s in (0:ℝ)..q,finiteSurface a s) at J
  simpa only [intervalIntegral.integral_neg,intervalIntegral.integral_div,q,hemisphere_weight_integral,finiteHalfArea] using J

theorem mutual_strictly_below_reflected {a L G w : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (lp : 0<L) (gp : 0<G) (M : finiteHalfArea a=optimizedHalf w) :
    diskMutual L G w<reflected L G a := by
  rw [entropy_scale,diskMutual,←M]
  exact mul_lt_mul_of_pos_left (by linarith only [strict_waist_area A]) (rt_scale_positive lp gp)

/-- At the transition keep both equal-area RT saddles, rather than
inserting a convention into an observable that depends on the saddle. -/
def reflectedSpectrum (L G w : ℝ) : Set ℝ := {x |
  (criticalModulus≤w ∧ x=0) ∨ ∃a:ℝ,MinimizingWaist w a ∧ finiteHalfArea a=optimizedHalf w ∧ x=reflected L G a}

theorem subcritical_member {L G w : ℝ} (H : 0<w ∧ w<criticalModulus) :
    reflected L G (selectedWaist w H)∈reflectedSpectrum L G w :=
  Or.inr ⟨_,(select_spec H).1,(optimized_below H).symm,rfl⟩

theorem critical_degenerate {L G : ℝ} (lp : 0<L) (gp : 0<G) :
    (0:ℝ)∈reflectedSpectrum L G criticalModulus ∧ ∃x∈reflectedSpectrum L G criticalModulus,0<x := by
  obtain ⟨a,M,H⟩ := critical_saddle_coexists
  refine ⟨Or.inl ⟨le_rfl,rfl⟩,reflected L G a,Or.inr ⟨a,M,?_,rfl⟩,reflected_positive M.1 lp gp⟩
  rw [optimized_above le_rfl]; unfold connectedArea at H; linarith

theorem disconnected_only {L G w : ℝ} (H : criticalModulus<w) : reflectedSpectrum L G w={0} := by
  ext x
  constructor
  · rintro (⟨_,rfl⟩|⟨a,M,E,rfl⟩)
    · rfl
    · have S := strict_support_past_transition H M.1
      rw [support_on_matching_waist M.2.1,E,optimized_above H.le] at S; exact (lt_irrefl _ S).elim
  · rintro rfl; exact Or.inl ⟨H.le,rfl⟩

#print axioms wedge_entropy_from_chart
#print axioms mutual_strictly_below_reflected
#print axioms critical_degenerate
end AdS4CFT3.AnnularRT.Wedge
