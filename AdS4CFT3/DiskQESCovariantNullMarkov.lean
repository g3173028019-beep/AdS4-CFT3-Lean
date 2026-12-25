import AdS4CFT3.DiskQESCovariantConeTraceDictionary
import AdS4CFT3.DiskQESCovariantLipschitzTrace
import AdS4CFT3.DiskQESCovariantCutoffAlmostEverywhere

/-!
# Vacuum light-cone Markov cancellation for transverse intersections in AdS₄

Min/max of smooth functions generally have corners: the ordinary
uniform C¹,¹ lemma is not sufficient for this equality. The actual
two cone extremal graphs for the union and intersection have bounded
positive Lipschitz inverse radii. Almost-everywhere differentiability
removes their extraordinary angles in the angular integral, at one
common physical z cutoff. The Einstein leading-order entropy combination
vanishes in the limit, not identically at each cutoff. Global HRT
selection and finite-G quantum conditional mutual information are
not derived from this classical saddle identity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskQES.ConeKernel

structure LipRim where
  invR : ℝ→ℝ
  lower : ℝ
  upper : ℝ
  positive : 0<lower
  range : ∀φ,invR φ∈Icc lower upper
  lip : ℝ≥0
  regular : LipschitzWith lip invR
  period : Function.Periodic invR (2*π)

def LipRim.area (b : LipRim) (p : ℝ) := RoughCutoff.familyArea p (fun φ t=>extension b.invR t φ)
def LipRim.length (b : LipRim) := RoughCutoff.reducedPerimeter b.invR

theorem LipRim.full_trace (b : LipRim) :
    (∀φ t,t∈Ioc (0:ℝ) 1→extension b.invR t φ∈Icc b.lower b.upper) ∧
    (∀φ t,t∈Ioc (0:ℝ) 1→|extension b.invR t φ-b.invR φ|≤((b.lip:ℝ)*firstConst)*t) ∧
    (∀ᵐ φ:ℝ,∀k>0,∃δ>0,∀t∈Ioo (0:ℝ) δ,|extension b.invR t φ-b.invR φ|≤k*t) := by
  refine ⟨?_,?_,?_⟩
  · intro φ t T; obtain ⟨Q,E⟩:=covers_depth T
    rw [←E,seam_translation Q b.period]; exact bounded_extension Q b.regular.continuous b.range φ
  · intro φ t T; obtain ⟨Q,E⟩:=covers_depth T
    rw [←E,seam_translation Q b.period]; exact lipschitz_uniform_trace b.regular Q φ
  · filter_upwards [ae_flat_rim b.regular] with φ H
    intro k kp; obtain ⟨δ,d,C⟩:=H k kp
    refine ⟨min δ 1,lt_min d zero_lt_one,?_⟩
    intro t T; have J : t∈Ioc (0:ℝ) 1 := ⟨T.1,(T.2.trans_le (min_le_right δ 1)).le⟩
    obtain ⟨Q,E⟩:=covers_depth J; rw [←E,seam_translation Q b.period]
    exact C _ Q (E.trans_lt (T.2.trans_le (min_le_left δ 1)))

theorem LipRim.cutoff_area (b : LipRim) :
    Tendsto (fun p=>b.area p-b.length/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  have A:=b.full_trace
  have c : 0≤firstConst := by unfold firstConst secondConst; positivity
  exact RoughCutoff.ae_finite_area (family_regular_measurable b.regular.continuous.measurable)
    b.regular.continuous.measurable b.positive (mul_nonneg b.lip.coe_nonneg c) b.range A.1 A.2.1 A.2.2

/-- Polar generators are filled up to radius R/invR; hence union
selects the smaller inverse radius and intersection the larger. -/
def unionCut (b c : LipRim) : LipRim where
  invR:=fun φ=>min (b.invR φ) (c.invR φ)
  lower:=min b.lower c.lower
  upper:=max b.upper c.upper
  positive:=lt_min b.positive c.positive
  range:=by intro φ; exact ⟨min_le_min (b.range φ).1 (c.range φ).1,
    (min_le_left _ _).trans ((b.range φ).2.trans (le_max_left _ _))⟩
  lip:=max b.lip c.lip
  regular:=b.regular.min c.regular
  period:=fun φ=>by change min (b.invR (φ+2*π)) (c.invR (φ+2*π))=_; rw [b.period φ,c.period φ]

def intersectionCut (b c : LipRim) : LipRim where
  invR:=fun φ=>max (b.invR φ) (c.invR φ)
  lower:=min b.lower c.lower
  upper:=max b.upper c.upper
  positive:=lt_min b.positive c.positive
  range:=by intro φ; exact ⟨(min_le_left _ _).trans ((b.range φ).1.trans (le_max_left _ _)),
    max_le_max (b.range φ).2 (c.range φ).2⟩
  lip:=max b.lip c.lip
  regular:=b.regular.max c.regular
  period:=fun φ=>by change max (b.invR (φ+2*π)) (c.invR (φ+2*π))=_; rw [b.period φ,c.period φ]

theorem LipRim.positive_length (b : LipRim) :
    IntervalIntegrable (fun φ=>1/b.invR φ) volume (-π) π :=
  RoughCutoff.perimeter_L1 b.regular.continuous.measurable b.positive (fun φ=>(b.range φ).1)

theorem cut_length_valuation (b c : LipRim) :
    (unionCut b c).length+(intersectionCut b c).length=b.length+c.length := by
  unfold LipRim.length RoughCutoff.reducedPerimeter
  rw [←intervalIntegral.integral_add ((unionCut b c).positive_length) ((intersectionCut b c).positive_length),
    ←intervalIntegral.integral_add b.positive_length c.positive_length]
  apply intervalIntegral.integral_congr; intro φ _
  change 1/min (b.invR φ) (c.invR φ)+1/max (b.invR φ) (c.invR φ)=_
  rcases le_total (b.invR φ) (c.invR φ) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

theorem classical_cone_markov (b c : LipRim) (L G : ℝ) :
    Tendsto (fun p=>L^2/(4*G)*(b.area p+c.area p-(unionCut b c).area p-(intersectionCut b c).area p))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let u:=unionCut b c; let i:=intersectionCut b c
  have A:=((b.cutoff_area.add c.cutoff_area).sub (u.cutoff_area.add i.cutoff_area)).const_mul (L^2/(4*G))
  simp only [sub_self,mul_zero] at A
  apply A.congr; intro p
  change (L^2/(4*G))*((b.area p-b.length/p+(c.area p-c.length/p))-
    (u.area p-u.length/p+(i.area p-i.length/p)))=(L^2/(4*G))*(b.area p+c.area p-u.area p-i.area p)
  have G0 : u.length+i.length=b.length+c.length:=cut_length_valuation b c
  linear_combination (norm:=ring_nf) (L^2/(4*G)*p⁻¹)*G0

#print axioms LipRim.cutoff_area
#print axioms cut_length_valuation
#print axioms classical_cone_markov
end AdS4CFT3.DiskQES.ConeKernel
