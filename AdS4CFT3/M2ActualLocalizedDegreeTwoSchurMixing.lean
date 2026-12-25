import AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight
import AdS4CFT3.M2ActualProtectedSingleTraceKKLetter

/-! # Genuine finite-N measured degree-two Schur cross Gram

The two Schur combinations of the literal closed trace
packets are the sum and difference of the identity and
two-cycle trace permutations, divided by two. The original
positive real localized kernel is symmetric, so their
off-diagonal pairing is precisely one quarter of the
difference between the identity and two-cycle self-pairings.
The verified original edge weights express this as half the
sum of normalized positive two-color deficits. At every
rank N≥2 it is strictly positive. Thus the earlier exact
algebraic Schur correspondence is not a Schur-orthogonal
Haar/Gaussian normalization of the actual localized form.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualLocalizedDegreeTwoSchurMixing
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType TraceCoefficients Coloring EdgeWord edgeWord actualProtectedPair actualProtectedGram
  actual_localized_feature_pair averagedEdgeWeight averaged_edge_perm sewnPair sewn_pair_is_feature_gram
  traceFeature represented)
open M2ActualDegreeTwoTraceSelfFeature (actual_two_slot_sewn_self)
open M2ActualDegreeTwoLocalizedGapWeight (twoCycle averagedDeficit actual_identity_averaged_weight
  actual_deficit_average_nonneg actual_deficit_average_pos)
variable {N:ℕ}

def identityPacket:TraceCoefficients 2:=Pi.single (1:TraceType 2) 1

def twoCyclePacket:TraceCoefficients 2:=Pi.single twoCycle 1

def schurPlus:TraceCoefficients 2:=(1/2:ℂ) • (identityPacket+twoCyclePacket)
def schurMinus:TraceCoefficients 2:=(1/2:ℂ) • (identityPacket-twoCyclePacket)

theorem cycle_ne_identity:twoCycle≠(1:TraceType 2):=by decide

theorem two_permutations:∀p:TraceType 2,p=1∨p=twoCycle:=by decide

theorem traceType_two_univ:(univ:Finset (TraceType 2))={1,twoCycle}:=by
  ext p
  simp [two_permutations p]

theorem plus_identity:schurPlus 1=1/2:=by
  simp [schurPlus,identityPacket,twoCyclePacket,Pi.single_apply,Ne.symm cycle_ne_identity]
theorem plus_cycle:schurPlus twoCycle=1/2:=by
  simp [schurPlus,identityPacket,twoCyclePacket,Pi.single_apply,cycle_ne_identity]
theorem minus_identity:schurMinus 1=1/2:=by
  simp [schurMinus,identityPacket,twoCyclePacket,Pi.single_apply,Ne.symm cycle_ne_identity]
theorem minus_cycle:schurMinus twoCycle= -(1/2):=by
  simp [schurMinus,identityPacket,twoCyclePacket,Pi.single_apply,cycle_ne_identity]

theorem original_two_site_pair_symm (s t:TraceType 2):
    actualProtectedPair (N:=N) s t=actualProtectedPair (N:=N) t s:=by
  rw [actual_localized_feature_pair,actual_localized_feature_pair]
  apply congrArg Complex.ofReal
  have S:=sewn_pair_is_feature_gram (N:=N) averagedEdgeWeight averaged_edge_perm s t
  have T:=sewn_pair_is_feature_gram (N:=N) averagedEdgeWeight averaged_edge_perm t s
  have E:(∑v:EdgeWord N 2,averagedEdgeWeight v*traceFeature s v*traceFeature t v)=
      ∑v:EdgeWord N 2,averagedEdgeWeight v*traceFeature t v*traceFeature s v:=by
    apply sum_congr rfl
    intro v _
    ring
  exact mul_left_cancel₀ (by norm_num : (Nat.factorial 2:ℝ)≠0) (S.trans (E.trans T.symm))

theorem actual_schur_cross_difference:
    actualProtectedGram schurPlus schurMinus N=
      (actualProtectedPair (N:=N) (n:=2) 1 1-actualProtectedPair (N:=N) twoCycle twoCycle)/4:=by
  unfold actualProtectedGram
  simp only [traceType_two_univ,Finset.sum_insert (show (1:TraceType 2)∉{twoCycle} by simpa using Ne.symm cycle_ne_identity),
    Finset.sum_singleton,plus_identity,plus_cycle,minus_identity,minus_cycle,
    star_div₀,star_one,star_ofNat]
  rw [original_two_site_pair_symm (N:=N) 1 twoCycle]
  ring

theorem actual_schur_cross_gap_formula:
    actualProtectedGram schurPlus schurMinus N=
      (((∑u:Coloring N 2,averagedDeficit u)/2:ℝ):ℂ):=by
  rw [actual_schur_cross_difference,actual_localized_feature_pair,actual_localized_feature_pair,
    actual_two_slot_sewn_self,actual_two_slot_sewn_self]
  have E:(∑u:Coloring N 2,averagedDeficit u)=
      (∑u:Coloring N 2,averagedEdgeWeight (edgeWord (1:TraceType 2) u))-
        (∑u:Coloring N 2,averagedEdgeWeight (edgeWord twoCycle u)):=by
    simp [averagedDeficit,actual_identity_averaged_weight,Finset.sum_sub_distrib]
  rw [E]
  push_cast
  ring

theorem actual_schur_cross_strictly_positive (hN:2≤N):
    0<(actualProtectedGram schurPlus schurMinus N).re:=by
  rw [actual_schur_cross_gap_formula,Complex.ofReal_re]
  apply div_pos _ (by norm_num)
  let u:Coloring N 2:=fun i=>⟨i.val,by omega⟩
  have U:u 0≠u 1:=by
    intro E
    have H:=congrArg Fin.val E
    simp [u] at H
  exact Finset.sum_pos' (fun v _=>actual_deficit_average_nonneg v)
    ⟨u,mem_univ u,actual_deficit_average_pos u U⟩

theorem actual_schur_cross_nonzero (hN:2≤N):
    actualProtectedGram schurPlus schurMinus N≠0:=by
  intro H
  simpa [H] using actual_schur_cross_strictly_positive hN

end M2ActualLocalizedDegreeTwoSchurMixing
#print axioms AdS4CFT3.M2ActualLocalizedDegreeTwoSchurMixing.actual_schur_cross_gap_formula
#print axioms AdS4CFT3.M2ActualLocalizedDegreeTwoSchurMixing.actual_schur_cross_nonzero
