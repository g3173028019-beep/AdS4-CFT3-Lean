import AdS4CFT3.HilbertDiagonal
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Uniformly bounded symbols on an arbitrary Hilbert basis yield bounded
operators. Symbols vanishing off finite sets at every positive threshold
yield compact operators, by an explicit norm estimate for finite-rank
truncations. -/
noncomputable section
namespace AdS4CFT3.HilbertMultiplier
open ContinuousLinearMap InnerProductSpace
open scoped ENNReal Topology
variable {ι 𝕜 E : Type*} [DecidableEq ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable (b : HilbertBasis ι 𝕜 E) (c : ι → 𝕜) {B : ℝ} (hB : 0≤B) (hc : ∀ i, ‖c i‖≤B)

private def entry (i : ι) := c i • ContinuousLinearMap.id 𝕜 𝕜

include hc in
private theorem entry_bound (i : ι) : ‖entry c i‖ ≤ B := by simpa [entry,norm_smul] using hc i

def multiplier : E →L[𝕜] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.mapCLM 2 (entry c) hB (entry_bound c hc)).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem repr_multiplier (x : E) (i : ι) :
    b.repr (multiplier b c hB hc x) i = c i * b.repr x i := by
  change b.repr (b.repr.symm _) i = _
  rw [LinearIsometryEquiv.apply_symm_apply];rfl

theorem norm_multiplier_le : ‖multiplier b c hB hc‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB;intro x
  change ‖b.repr.symm ((lp.mapCLM 2 (entry c) hB (entry_bound c hc)) (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map,←b.repr.norm_map x]
  exact (lp.mapCLM 2 (entry c) hB (entry_bound c hc)).le_of_opNorm_le (lp.norm_mapCLM_le 2 _ _ _) _

/-- The finite-rank approximation, without a uniform bound requirement. -/
def truncation (s : Finset ι) : E →L[𝕜] E :=
  ∑ i ∈ s, rankOne 𝕜 (c i • b i) (b i)

theorem repr_truncation (s : Finset ι) (x : E) (j : ι) :
    b.repr (truncation b c s x) j = (if j∈s then c j else 0) * b.repr x j := by
  simp only [truncation,_root_.sum_apply,rankOne_apply,map_sum,map_smul,
    b.repr_self,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
    smul_eq_mul,lp.single_apply,Pi.single_apply]
  by_cases hj : j∈s
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [b.repr_apply_apply,mul_comm]
    · intro i _ hi;simp [hi,Ne.symm hi]
    · simp [hj]
  · rw [if_neg hj,zero_mul];apply Finset.sum_eq_zero
    intro i hi;have hij : i≠j := fun h => hj (h ▸ hi)
    simp [hij,Ne.symm hij]

theorem truncation_compact (s : Finset ι) : IsCompactOperator (truncation b c s) := by
  change (∑ i ∈ s, rankOne 𝕜 (c i • b i) (b i)) ∈ compactOperator (RingHom.id 𝕜) E E
  apply Submodule.sum_mem;intro i _
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 (c i • b i))

theorem truncation_error (s : Finset ι) {δ : ℝ} (hδ : 0≤δ)
    (ht : ∀ i, i∉s → ‖c i‖≤δ) :
    ‖multiplier b c hB hc - truncation b c s‖ ≤ δ := by
  let t : ι → 𝕜 := fun i => if i∈s then 0 else c i
  have ht' (i : ι) : ‖t i‖≤δ := by by_cases hi : i∈s <;> simp [t,hi,hδ,ht]
  have eqn : multiplier b c hB hc - truncation b c s = multiplier b t hδ ht' := by
    apply ContinuousLinearMap.ext;intro x;apply b.repr.injective;ext i
    rw [_root_.sub_apply,map_sub]
    change b.repr (multiplier b c hB hc x) i-b.repr (truncation b c s x) i=_
    rw [repr_multiplier,repr_truncation,repr_multiplier];by_cases hi : i∈s <;> simp [t,hi]
  rw [eqn];exact norm_multiplier_le b t hδ ht'

/-- Finite-rank cutoffs converge in *operator norm* for every symbol
vanishing at infinity, hence its Hilbert multiplier is compact. -/
theorem compact_of_vanishes
    (hvan : ∀ ε : ℝ, 0<ε → ∃ s : Finset ι, ∀ i, i∉s → ‖c i‖≤ε) :
    IsCompactOperator (multiplier b c hB hc) := by
  change multiplier b c hB hc ∈ {T : E →L[𝕜] E | IsCompactOperator T}
  rw [← (isClosed_setOfPred_isCompactOperator (σ₁₂:=RingHom.id 𝕜) (M₁:=E) (M₂:=E)).closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε;obtain ⟨s,hs⟩ := hvan (ε/2) (half_pos hε)
  refine ⟨truncation b c s,truncation_compact b c s,?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (truncation_error b c hB hc s (half_pos hε).le hs) (half_lt_self hε)

end AdS4CFT3.HilbertMultiplier
#print axioms AdS4CFT3.HilbertMultiplier.compact_of_vanishes
