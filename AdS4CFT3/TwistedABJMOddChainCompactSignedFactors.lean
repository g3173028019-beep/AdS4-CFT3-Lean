import AdS4CFT3.TwistedABJMOddChainCompactCoefficient
import AdS4CFT3.TwistedABJMOddChainScoreScaling
import AdS4CFT3.TwistedABJMOddChainFullRankMeasure
/-! # Exact common compact phase of the arbitrary odd-chain handle
At unitary reciprocal seeds all scaled chiral quartets are positive.
The signed edge Gram is a real nonzero determinant and the normal
scores are individual real numbers. Hence the squared rescaled
Jacobian is positive. The Weyl product is itself real (independent
of its sign), and its square is positive. The only phase in the
finite limiting original handle is the actual universal (-1)^(N²).
No claim about other partitions or the full Bethe sum enters. -/
noncomputable section
open scoped Classical Matrix Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter Matrix

private theorem real_of_conj_fixed {z:ℂ}(h:conj z=z):z=(z.re:ℂ):=by
  have E:=congrArg Complex.im h
  simp only [Complex.conj_im] at E
  have H:z.im=0:=by linarith
  apply Complex.ext <;>simp [H]

theorem signed_gram_det_real (m:ℕ):
    ∃r:ℝ,r≠0∧(incidenceDifference m*incidenceSum m).det=(r:ℂ):=by
  let M:=incidenceDifference m*incidenceSum m
  have C:M.map conj=M:=by
    ext e f
    change conj (M e f)=M e f
    unfold M
    rw [edge_gram_entry]
    split_ifs <;>simp
  have E:conj M.det=M.det:=by
    change (starRingEnd ℂ) M.det=M.det
    rw [RingHom.map_det]
    change (M.map conj).det=M.det
    rw [C]
  have H:=real_of_conj_fixed E
  refine ⟨M.det.re,?_,H⟩
  intro Z
  apply signed_edge_gram_nonzero m
  change M.det=0
  rw [H,Z,ofReal_zero]

theorem compact_vector_weyl_is_real {J:Type*}[Fintype J][DecidableEq J](x:J→ℂ)(U:∀i,‖x i‖=1)
    (N:∀i,x i≠0)(I:Function.Injective x):
    ∃r:ℝ,r≠0∧vectorWeyl x=(r:ℂ):=by
  have E(i j:J):conj (vectorEntry x i j)=vectorEntry x j i:=by
    unfold vectorEntry
    by_cases H:j=i
    · subst j;simp
    · simp only [if_neg H,if_neg (Ne.symm H),map_sub,map_one]
      rw [←Complex.inv_eq_conj (show ‖x j/x i‖=1 by rw [norm_div,U,U,div_one]),inv_div]
  have F:conj (vectorWeyl x)=vectorWeyl x:=by
    simp only [vectorWeyl,map_prod,E]
    exact Finset.prod_comm
  have G:=real_of_conj_fixed F
  refine ⟨(vectorWeyl x).re,?_,G⟩
  intro H
  apply vector_weyl_nonzero_of_distinct x I N
  rw [G,H,ofReal_zero]

namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem compact_normalPoleScore_real (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(e:ChainEdges m):
    ∃r:ℝ,r≠0∧D.normalPoleScore (0,0) e=(r:ℂ):=by
  rcases e with j|j
  · let α:=unitGap (D.leftBoundary j.val)
    have H:0<α:=unitGap_positive (D.left_boundary_not_one j.isLt)
    refine ⟨α,H.ne',?_⟩
    change normalScoreA D.a D.b 0 (D.aNormal j 0)=(α:ℂ)
    rw [first_score_boundary D.na (D.aNormal_plus_one_ne j),neg_div,D.normalA_gap_exact A B T j,neg_neg]
  · let β:=unitGap (D.rightBoundary (j.val+1))
    have H:0<β:=unitGap_positive (D.right_boundary_not_one (by omega) j.isLt)
    refine ⟨-β,neg_ne_zero.mpr H.ne',?_⟩
    change normalScoreB D.a D.b 0 (D.bNormal j 0)=((-β:ℝ):ℂ)
    rw [second_score_boundary D.nb (D.bNormal_minus_one_ne j),D.normalB_gap_exact A B T j,ofReal_neg]


#print axioms signed_gram_det_real
#print axioms compact_vector_weyl_is_real
#print axioms compact_normalPoleScore_real
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain
