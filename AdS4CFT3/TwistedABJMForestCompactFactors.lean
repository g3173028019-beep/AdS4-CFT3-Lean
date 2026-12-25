import AdS4CFT3.TwistedABJMForestTrueHandleLimit
import AdS4CFT3.TwistedABJMStarCompactWeightSign
/-! # Compact physical forest factor signs and nonzero real boundary data
When the same three external reciprocal fugacities are unitary,
every amplitude and physical seed root is unitary. All scaled
quartets have positive real coefficients: nonedges are products
of squared unit gaps, exceptional A/B edges are a ratio of two
positive gaps. Signed normal tangent scores and the exact Gram
determinant are real and nonzero. -/
noncomputable section
open scoped Classical Matrix Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex Filter Matrix

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

include D in
theorem compact_B_norm (B:‖P.b‖=1)(T:‖P.τ‖=1):‖P.B‖=1:=by simp [Parameters.B,norm_mul,norm_pow,B,T]
include D in
theorem compact_A_norm (A:‖P.a‖=1)(T:‖P.τ‖=1):‖P.A‖=1:=by simp [Parameters.A,norm_mul,norm_pow,A,T]
include D in
theorem compact_q_norm (A:‖P.a‖=1)(B:‖P.b‖=1):‖P.q‖=1:=by simp [Parameters.q,norm_div,A,B]

theorem compact_amplitude_norm (B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C):‖D.componentAmplitude c‖=1:=by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) P.level.ne').mp
  rw [←norm_pow,D.componentAmplitude_power,norm_zpow,D.compact_B_norm B T,_root_.one_zpow]

theorem compact_actual_base_norms(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1):
    (∀i,‖D.actualLower (0,0) i‖=1)∧(∀j,‖D.actualUpper (0,0) j‖=1):=by
  constructor
  · intro i;rw [D.actualLower_zero]
    simp [lowerRoot,normalizedLower,Parameters.coordinate,norm_mul,norm_zpow,
      D.compact_amplitude_norm B T,D.compact_q_norm A B]
  · intro j;rw [D.actualUpper_zero]
    simp [upperRoot,normalizedUpper,Parameters.coordinate,norm_mul,norm_zpow,
      D.compact_amplitude_norm B T,D.compact_q_norm A B,B]

theorem compact_leftBoundary_norm(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:ℕ):
    ‖D.primaryLeftBoundary c j‖=1:=by
  cases E:S.excess c <;>simp [primaryLeftBoundary,E,norm_zpow,D.compact_B_norm B T,D.compact_A_norm A T]
theorem compact_rightBoundary_norm(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:ℕ):
    ‖D.primaryRightBoundary c j‖=1:=by
  cases E:S.excess c <;>simp [primaryRightBoundary,E,norm_zpow,D.compact_B_norm B T,D.compact_A_norm A T]

def aLimit(c:C)(j:Fin (S.halfLength c)):ℂ:=match S.excess c with
  | .left=>D.primaryLeftBoundary c j.val
  | .right=>D.primaryRightBoundary c (j.val+1)
def bLimit(c:C)(j:Fin (S.halfLength c)):ℂ:=match S.excess c with
  | .left=>D.primaryRightBoundary c (j.val+1)
  | .right=>D.primaryLeftBoundary c j.val

theorem aNormal_base_value(c:C)(j:Fin (S.halfLength c)):D.aNormal c j 0=D.aLimit c j-1:=by
  cases E:S.excess c <;>simp [aNormal,aLimit,E,D.leftValue_zero,D.rightValue_zero]
theorem bNormal_base_value(c:C)(j:Fin (S.halfLength c)):D.bNormal c j 0=1-D.bLimit c j:=by
  cases E:S.excess c <;>simp [bNormal,bLimit,E,D.leftValue_zero,D.rightValue_zero]

theorem aLimit_not_one(c:C)(j:Fin (S.halfLength c)):D.aLimit c j≠1:=by
  cases E:S.excess c
  · simp only [aLimit,E];exact D.primaryLeft_nontrivial c j.isLt
  · simp only [aLimit,E];exact D.primaryRight_nontrivial c (by omega) j.isLt
theorem bLimit_not_one(c:C)(j:Fin (S.halfLength c)):D.bLimit c j≠1:=by
  cases E:S.excess c
  · simp only [bLimit,E];exact D.primaryRight_nontrivial c (by omega) j.isLt
  · simp only [bLimit,E];exact D.primaryLeft_nontrivial c j.isLt

theorem aLimit_norm(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):‖D.aLimit c j‖=1:=by
  cases E:S.excess c <;>simp [aLimit,E,D.compact_leftBoundary_norm A B T,D.compact_rightBoundary_norm A B T]
theorem bLimit_norm(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):‖D.bLimit c j‖=1:=by
  cases E:S.excess c <;>simp [bLimit,E,D.compact_leftBoundary_norm A B T,D.compact_rightBoundary_norm A B T]

theorem aNormal_gap_exact(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):
    (D.aNormal c j 0)^2/(1+D.aNormal c j 0)= -(unitGap (D.aLimit c j):ℂ):=by
  rw [D.aNormal_base_value,show 1+(D.aLimit c j-1)=D.aLimit c j by ring]
  exact unitary_gap_ratio (D.aLimit_norm A B T c j)
theorem bNormal_gap_exact(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):
    (D.bNormal c j 0)^2/(1-D.bNormal c j 0)= -(unitGap (D.bLimit c j):ℂ):=by
  rw [D.bNormal_base_value,show 1-(1-D.bLimit c j)=D.bLimit c j by ring,
      show (1-D.bLimit c j)^2=(D.bLimit c j-1)^2 by ring]
  exact unitary_gap_ratio (D.bLimit_norm A B T c j)

include D in
theorem fugacity_gap_exact(A:‖P.a‖=1)(B:‖P.b‖=1):
    (P.a-P.b)^2/(P.a*P.b)= -(unitGap (P.a/P.b):ℂ):=by
  rw [←unitary_gap_ratio (show ‖P.a/P.b‖=1 by rw [norm_div,A,B,div_one])]
  field_simp [P.a_ne,P.b_ne] <;>ring

theorem positive_first_edge_quartet(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):
    ∃r:ℝ,0<r∧firstChiralScale P.a P.b 0 (D.aNormal c j 0)=(r:ℂ):=by
  let γ:=unitGap (P.a/P.b)
  let α:=unitGap (D.aLimit c j)
  have G:0<γ:=unitGap_positive (fun E=>D.external_a_ne_b ((div_eq_one_iff_eq P.b_ne).mp E))
  have H:0<α:=unitGap_positive (D.aLimit_not_one c j)
  refine ⟨γ/α,div_pos G H,?_⟩
  rw [first_chiral_boundary_coefficient P.a_ne P.b_ne (D.aNormal_zero_ne c j)]
  calc
    _=((P.a-P.b)^2/(P.a*P.b))/((D.aNormal c j 0)^2/(1+D.aNormal c j 0)):=by
      field_simp [P.a_ne,P.b_ne,D.aNormal_zero_ne c j,D.aNormal_plus_one_nonzero c j 0] <;>ring
    _=_:=by rw [D.fugacity_gap_exact A B,D.aNormal_gap_exact A B T c j,neg_div_neg_eq,ofReal_div]

theorem positive_second_edge_quartet(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(c:C)(j:Fin (S.halfLength c)):
    ∃r:ℝ,0<r∧secondChiralScale P.a P.b 0 (D.bNormal c j 0)=(r:ℂ):=by
  let γ:=unitGap (P.a/P.b)
  let β:=unitGap (D.bLimit c j)
  have G:0<γ:=unitGap_positive (fun E=>D.external_a_ne_b ((div_eq_one_iff_eq P.b_ne).mp E))
  have H:0<β:=unitGap_positive (D.bLimit_not_one c j)
  refine ⟨γ/β,div_pos G H,?_⟩
  rw [second_chiral_boundary_coefficient P.a_ne P.b_ne (D.bNormal_zero_ne c j)]
  calc
    _=((P.a-P.b)^2/(P.a*P.b))/((D.bNormal c j 0)^2/(1-D.bNormal c j 0)):=by
      field_simp [P.a_ne,P.b_ne,D.bNormal_zero_ne c j,D.bNormal_minus_one_nonzero c j 0] <;>ring
    _=_:=by rw [D.fugacity_gap_exact A B,D.bNormal_gap_exact A B T c j,neg_div_neg_eq,ofReal_div]

theorem compact_quartetScale_positive(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)
    (i:S.LowerVertices)(j:S.UpperVertices):
    ∃r:ℝ,0<r∧D.quartetScale i j (0,0)=(r:ℂ):=by
  unfold quartetScale
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H,edgeQuartet]
    split_ifs
    · exact D.positive_first_edge_quartet A B T _ _
    · exact D.positive_second_edge_quartet A B T _ _
  · simp only [dif_neg H]
    obtain ⟨L,U⟩:=D.compact_actual_base_norms A B T
    obtain ⟨E,F⟩:=D.nonincident_ratio_avoids i j H
    let r:=D.pairRatio i j (0,0)
    have R:‖r‖=1:=by unfold r pairRatio;rw [norm_div,U,L,div_one]
    have G:0<unitGap (r/P.a):=unitGap_positive (fun z=>E ((div_eq_one_iff_eq P.a_ne).mp z))
    have H':0<unitGap (r/P.b):=unitGap_positive (fun z=>F ((div_eq_one_iff_eq P.b_ne).mp z))
    exact ⟨unitGap (r/P.a)*unitGap (r/P.b),mul_pos G H',unitary_four_chiral_positive A B R⟩

theorem compact_allQuartets_positive(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1):
    ∃r:ℝ,0<r∧D.scaledAllQuartets (0,0)=(r:ℂ):=by
  choose r hp hr using D.compact_quartetScale_positive A B T
  refine ⟨∏i:S.LowerVertices,∏j:S.UpperVertices,r i j,
    prod_pos (fun i _=>prod_pos (fun j _=>hp i j)),?_⟩
  simp only [scaledAllQuartets,hr,Complex.ofReal_prod]

theorem compact_normalPoleScore_real(A:‖P.a‖=1)(B:‖P.b‖=1)(T:‖P.τ‖=1)(e:S.EdgeVertices):
    ∃r:ℝ,r≠0∧D.normalPoleScore (0,0) e=(r:ℂ):=by
  unfold normalPoleScore
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    let α:=unitGap (D.aLimit e.1 (S.edgeIndex e))
    have G:0<α:=unitGap_positive (D.aLimit_not_one _ _)
    refine ⟨α,G.ne',?_⟩
    rw [first_score_boundary P.a_ne (D.aNormal_plus_one_nonzero _ _ _),neg_div,D.aNormal_gap_exact A B T,neg_neg]
  · simp only [if_neg H]
    let β:=unitGap (D.bLimit e.1 (S.edgeIndex e))
    have G:0<β:=unitGap_positive (D.bLimit_not_one _ _)
    refine ⟨-β,neg_ne_zero.mpr G.ne',?_⟩
    rw [second_score_boundary P.b_ne (D.bNormal_minus_one_nonzero _ _ _),D.bNormal_gap_exact A B T,ofReal_neg]

end ForestSeed
#print axioms ForestSeed.compact_allQuartets_positive
#print axioms ForestSeed.compact_normalPoleScore_real
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

