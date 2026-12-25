import AdS4CFT3.TwistedABJMOddChainQuartetScaling
import AdS4CFT3.TwistedABJMStarCompactWeightSign
/-! # Compact odd-chain microscopic quartet signs
Under unitary reciprocal fugacities the chain and detached spectator
seed holonomies lie on the unit circle. Every regular quartet is a
product of two positive unit gaps. The two exceptional quadratic
coefficients are also positive, since their apparent complex ratios
reduce to the ratio of strictly positive unit gaps. This holds for
all finite resonant chain lengths. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem compact_seed_amplitudes (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ‖D.c‖=1∧‖D.z‖=1:=by
  constructor
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.positiveLevel.ne').mp
    rw [←norm_pow,D.rootPower,norm_pow,norm_mul,T,norm_pow,B,one_pow,mul_one,one_pow]
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.positiveLevel.ne').mp
    have H:=congrArg norm D.spectatorPower
    simpa only [norm_mul,T,one_mul,norm_pow,norm_one] using H

theorem compact_seed_coordinates (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    (∀i,‖D.actualLow (0,0) i‖=1)∧(∀j,‖D.actualHigh (0,0) j‖=1):=by
  obtain ⟨C,Z⟩:=D.compact_seed_amplitudes A B T
  have Q:‖D.ratio‖=1:=by simp [ratio,norm_div,A,B]
  have LU(i:ℕ):‖D.seedLow i‖=1:=by simp [seedLow,norm_mul,norm_pow,Q,C]
  constructor
  · intro i;rw [D.actualLow_zero];exact LU i.val
  · intro j
    refine Fin.lastCases ?_ (fun j'=>?_) j
    · rw [D.actualHigh_zero_spectator];exact Z
    · rw [D.actualHigh_zero_chain,seedHigh,norm_mul,A,LU,one_mul]

theorem compact_link_boundary_norms (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(j:Fin m):
    ‖D.leftBoundary j.val‖=1 ∧ ‖D.rightBoundary (j.val+1)‖=1:=by
  constructor
  · simp [leftBoundary,Bpower,norm_zpow,norm_mul,norm_pow,B,T]
  · simp [rightBoundary,Apower,norm_zpow,norm_mul,norm_pow,A,T]

theorem normalA_gap_exact (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(j:Fin m):
    (D.aNormal j 0)^2/(1+D.aNormal j 0)= -(unitGap (D.leftBoundary j.val):ℂ):=by
  have E:D.aNormal j 0=D.leftBoundary j.val-1:=by simp [aNormal]
  rw [E,show 1+(D.leftBoundary j.val-1)=D.leftBoundary j.val by ring]
  exact unitary_gap_ratio (D.compact_link_boundary_norms A B T j).1

theorem normalB_gap_exact (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(j:Fin m):
    (D.bNormal j 0)^2/(1-D.bNormal j 0)= -(unitGap (D.rightBoundary (j.val+1)):ℂ):=by
  have E:D.bNormal j 0=1-D.rightBoundary (j.val+1):=by simp [bNormal]
  rw [E,show 1-(1-D.rightBoundary (j.val+1))=D.rightBoundary (j.val+1) by ring,
    show (1-D.rightBoundary (j.val+1))^2=(D.rightBoundary (j.val+1)-1)^2 by ring]
  exact unitary_gap_ratio (D.compact_link_boundary_norms A B T j).2

theorem fugacity_gap_exact (A:‖D.a‖=1)(B:‖D.b‖=1):
    (D.a-D.b)^2/(D.a*D.b)= -(unitGap (D.a/D.b):ℂ):=by
  rw [←unitary_gap_ratio (show ‖D.a/D.b‖=1 by rw [norm_div,A,B,div_one])]
  field_simp [D.na,D.nb] <;>ring

theorem positive_first_quartet_boundary (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(j:Fin m):
    ∃r:ℝ,0<r∧firstChiralScale D.a D.b 0 (D.aNormal j 0)=(r:ℂ):=by
  let γ:=unitGap (D.a/D.b)
  let α:=unitGap (D.leftBoundary j.val)
  have G:0<γ:=unitGap_positive (fun h=>D.a_ne_b ((div_eq_one_iff_eq D.nb).mp h))
  have H:0<α:=unitGap_positive (D.left_boundary_not_one j.isLt)
  refine ⟨γ/α,div_pos G H,?_⟩
  rw [first_chiral_boundary_coefficient D.na D.nb (D.aNormal_zero_ne j)]
  calc
    _=((D.a-D.b)^2/(D.a*D.b))/((D.aNormal j 0)^2/(1+D.aNormal j 0)):=by
      field_simp [D.na,D.nb,D.aNormal_zero_ne j,D.aNormal_plus_one_ne j] <;>ring
    _=_:=by rw [D.fugacity_gap_exact A B,D.normalA_gap_exact A B T j,neg_div_neg_eq,Complex.ofReal_div]

theorem positive_second_quartet_boundary (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(j:Fin m):
    ∃r:ℝ,0<r∧secondChiralScale D.a D.b 0 (D.bNormal j 0)=(r:ℂ):=by
  let γ:=unitGap (D.a/D.b)
  let β:=unitGap (D.rightBoundary (j.val+1))
  have G:0<γ:=unitGap_positive (fun h=>D.a_ne_b ((div_eq_one_iff_eq D.nb).mp h))
  have H:0<β:=unitGap_positive (D.right_boundary_not_one (by omega) j.isLt)
  refine ⟨γ/β,div_pos G H,?_⟩
  rw [second_chiral_boundary_coefficient D.na D.nb (D.bNormal_zero_ne j)]
  calc
    _=((D.a-D.b)^2/(D.a*D.b))/((D.bNormal j 0)^2/(1-D.bNormal j 0)):=by
      field_simp [D.na,D.nb,D.bNormal_zero_ne j,D.bNormal_minus_one_ne j] <;>ring
    _=_:=by rw [D.fugacity_gap_exact A B,D.normalB_gap_exact A B T j,neg_div_neg_eq,Complex.ofReal_div]

theorem positive_regular_quartet_boundary (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)
    (i j:Fin (m+1))(P:D.offRatio i j (0,0)≠D.a)(Q:D.offRatio i j (0,0)≠D.b):
    ∃r:ℝ,0<r∧relativeChiral D.a D.b 0 (D.offRatio i j (0,0))=(r:ℂ):=by
  obtain ⟨L,U⟩:=D.compact_seed_coordinates A B T
  let r:=D.offRatio i j (0,0)
  have R:‖r‖=1:=by unfold r offRatio;rw [norm_div,U,L,div_one]
  have G:0<unitGap (r/D.a):=unitGap_positive (fun h=>P ((div_eq_one_iff_eq D.na).mp h))
  have H:0<unitGap (r/D.b):=unitGap_positive (fun h=>Q ((div_eq_one_iff_eq D.nb).mp h))
  exact ⟨unitGap (r/D.a)*unitGap (r/D.b),mul_pos G H,unitary_four_chiral_positive A B R⟩

theorem positive_quartet_boundary (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1)(i j:Fin (m+1)):
    ∃r:ℝ,0<r∧D.quartetScale i j (0,0)=(r:ℂ):=by
  unfold quartetScale
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases I:i.val=j.val
    · simp only [if_pos I];exact D.positive_first_quartet_boundary A B T ⟨j.val,h⟩
    · simp only [if_neg I]
      by_cases J:i.val=j.val+1
      · simp only [if_pos J];exact D.positive_second_quartet_boundary A B T ⟨j.val,h⟩
      · simp only [if_neg J]
        obtain ⟨P,Q⟩:=D.offRatio_base_avoids_chain_divisors h I J
        exact D.positive_regular_quartet_boundary A B T i j P Q
  · simp only [dif_neg h]
    obtain ⟨P,Q⟩:=D.offRatio_base_avoids_spectator_divisors (i:=i) h
    exact D.positive_regular_quartet_boundary A B T i j P Q

theorem positive_all_quartet_boundary (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ∃r:ℝ,0<r∧D.scaledAllQuartets (0,0)=(r:ℂ):=by
  choose r hr er using D.positive_quartet_boundary A B T
  refine ⟨∏i:Fin (m+1),∏j:Fin (m+1),r i j,
    prod_pos (fun i _=>prod_pos (fun j _=>hr i j)),?_⟩
  simp only [scaledAllQuartets,er,Complex.ofReal_prod]

#print axioms positive_all_quartet_boundary
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

