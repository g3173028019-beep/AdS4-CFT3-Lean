import AdS4CFT3.MellinMixedKKSixMomentOpticalLaw
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-!
# A necessary and sufficient all-order test for the full KK angular law

The six measured coefficients leave a sharp interval. An entire
positive boundary angular response is different: it equals the 11D
pushforward as a Borel measure if and only if its moments obey the
specific first-order bulk edge recurrence for every order. This is a
precise remaining AdS4/CFT3 target, *not* an assumption that the CFT
recurrence holds above the computed radial orders.
-/
namespace AdS4CFT3.MellinMixedKKFullAngleCriterion
open Set Real Polynomial MeasureTheory Finset
open scoped BoundedContinuousFunction
open MellinMixedKKSixMomentAngularEnvelope (Supported powers)
open MellinMixedKKSixMomentOpticalLaw (angles physical_support)
open MellinMixedKKOpticalMoments (coord coord_cont moment)
open MellinMixedKKInwardJets (jet)
noncomputable section

def coef (μ:Measure ℝ) (n:ℕ):ℝ:=∫u,u^n ∂μ
def bulk:Measure ℝ:=angles.map coord
def law (μ:Measure ℝ):Prop:=∀n:ℕ,(2*((n:ℝ)+1)+1)*coef μ (n+1)=1+((n:ℝ)+1)*coef μ n

instance angleProbability:IsProbabilityMeasure angles:=by
  constructor;simp [angles,Measure.restrict_apply,Real.volume_Ioc]

instance bulkProbability:IsProbabilityMeasure bulk:=(Measure.isProbabilityMeasure_map_iff
  (μ:=angles) coord_cont.measurable.aemeasurable).2 inferInstance

theorem bulk_support:Supported id bulk:=by
  unfold bulk Supported
  exact (ae_map_iff coord_cont.measurable.aemeasurable measurableSet_Icc).2 physical_support

theorem bulk_edge (n:ℕ):coef bulk n=jet n:=by
  unfold bulk coef
  rw [integral_map (μ:=angles) (f:=fun u:ℝ=>u^n) coord_cont.measurable.aemeasurable (by fun_prop),
    MellinMixedKKPositiveEdgeData.actual_moments]
  unfold angles moment;rw [intervalIntegral.integral_of_le zero_le_one]

theorem bulk_recurrence:law bulk:=by
  intro n;simp only [bulk_edge];exact MellinMixedKKPositiveEdgeData.recurrence n

theorem normalized {μ:Measure ℝ} [IsProbabilityMeasure μ]:coef μ 0=1:=by simp [coef]

theorem all_moments {μ:Measure ℝ} [IsProbabilityMeasure μ] (H:law μ) (n:ℕ):coef μ n=coef bulk n:=by
  induction n with
  | zero=>rw [normalized,normalized]
  | succ n ih=>
    have a:=H n;have b:=bulk_recurrence n;rw [ih] at a
    have nz:2*((n:ℝ)+1)+1≠0:=by positivity
    exact mul_left_cancel₀ nz (a.trans b.symm)

theorem poly_integrable {μ:Measure ℝ} [IsFiniteMeasure μ] (S:Supported id μ) (P:ℝ[X]):
    Integrable (fun u=>P.eval u) μ:=by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ (fun i _=>(powers (U:=id) measurable_id S i).const_mul _)

theorem polynomial_readout {μ:Measure ℝ} [IsFiniteMeasure μ] (S:Supported id μ) (P:ℝ[X]):
    (∫u,P.eval u ∂μ)=∑i∈range (P.natDegree+1),P.coeff i*coef μ i :=by
  simp_rw [Polynomial.eval_eq_sum_range]
  have term (i:ℕ):Integrable (fun u:ℝ=>P.coeff i*u^i) μ:=(powers (U:=id) measurable_id S i).const_mul _
  rw [integral_finsetSum _ (fun i _=>term i)]
  simp only [integral_const_mul,coef]

theorem compact_error {μ:Measure ℝ} [IsProbabilityMeasure μ] (S:Supported id μ)
    (f:ℝ→ᵇℝ) (P:ℝ[X]) (ε:ℝ) (h:∀u∈Icc (1/2:ℝ) 1,|P.eval u-f u|<ε):
    |(∫u,P.eval u ∂μ)-(∫u,f u ∂μ)|≤ε:=by
  rw [←integral_sub (poly_integrable S P) (f.integrable μ)]
  have bound:∀ᵐu∂μ,‖P.eval u-f u‖≤ε:=S.mono (fun u su=>by simpa only [Real.norm_eq_abs] using (h u su).le)
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le (integrable_const (μ:=μ) ε) bound

theorem same_law {μ ν:Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S:Supported id μ) (T:Supported id ν) (same:∀j,coef μ j=coef ν j):μ=ν:=by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra ne
  let d:=|(∫u,f u ∂μ)-(∫u,f u ∂ν)|
  have D:0<d:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨P,fit⟩:=exists_polynomial_near_of_continuousOn (1/2:ℝ) 1 f f.continuous.continuousOn (d/3) (by positivity)
  have A:=compact_error S f P _ fit
  have B:=compact_error T f P _ fit
  have Q:(∫u,P.eval u ∂μ)=∫u,P.eval u ∂ν:=by simp only [polynomial_readout S,polynomial_readout T,same]
  have triangle:=abs_sub_le (∫u,f u ∂μ) (∫u,P.eval u ∂μ) (∫u,f u ∂ν)
  rw [Q] at triangle
  rw [abs_sub_comm (∫u,f u ∂μ) (∫u,P.eval u ∂ν)] at triangle
  rw [Q] at A
  change d≤_ at triangle
  linarith

/-- Borel equality, not just equality of the formal edge power series. -/
theorem iff_bulk {μ:Measure ℝ} [IsProbabilityMeasure μ] (S:Supported id μ):
    law μ ↔ μ=bulk:=⟨fun H=>same_law S bulk_support (all_moments H),fun E=>E ▸ bulk_recurrence⟩

#print axioms iff_bulk
end
end AdS4CFT3.MellinMixedKKFullAngleCriterion
