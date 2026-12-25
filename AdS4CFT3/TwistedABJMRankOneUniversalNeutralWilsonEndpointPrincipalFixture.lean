import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonEndpointSupport
import AdS4CFT3.TwistedABJMRankOneUniversalPrincipalExactCancellation
/-! # Concrete true endpoint obstruction in the positive central chamber

Take the standard principal angles (1/8,1/4,1/4,3/8),
level 7, unit topological fugacity -i, and universal
genus three with n=-1. Insert a genuine lower Wilson
winding 4 and upper winding 3: D=7, m=1=p and b=3.
The formal all-ratio Laurent sum vanishes since k>2p+|b|
and |b|>2p. But exactly one actual forbidden candidate,
r=-i, has a nonzero missing Laurent term: only the upper
doublet vanishes there. Hence the true complete original
signed inserted index is NONZERO. This is a same-convention
physical counterexample to blindly extending the
strict-range winding selection to the endpoint. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rankOneNeutralEndpointPrincipalAngles:Angles:=![1/8,1/4,1/4,3/8]

theorem rank_one_neutral_endpoint_principal:
    principalAngles rankOneNeutralEndpointPrincipalAngles:=by
  refine ⟨?_,?_⟩
  · intro a;fin_cases a <;>norm_num [rankOneNeutralEndpointPrincipalAngles]
  · norm_num [rankOneNeutralEndpointPrincipalAngles,Fin.sum_univ_four]

theorem rank_one_neutral_endpoint_principal_central:
    ∀a,rankOneNeutralEndpointPrincipalAngles a<1/2:=by
  intro a;fin_cases a <;>norm_num [rankOneNeutralEndpointPrincipalAngles]

abbrev endpointPrincipalY:=phaseFugacity rankOneNeutralEndpointPrincipalAngles

theorem endpoint_principal_Y0: endpointPrincipalY 0=rankOneRelativeAngle (1/8):=by
  unfold endpointPrincipalY
  rw [phase_fugacity_eq_relative_angle];rfl

theorem endpoint_principal_Y1: endpointPrincipalY 1=I:=by
  unfold endpointPrincipalY
  rw [phase_fugacity_eq_relative_angle]
  exact rank_one_relative_angle_quarter

theorem endpoint_principal_Y2: endpointPrincipalY 2=I:=by
  unfold endpointPrincipalY
  rw [phase_fugacity_eq_relative_angle]
  exact rank_one_relative_angle_quarter

theorem endpoint_principal_Y3: endpointPrincipalY 3=I*rankOneRelativeAngle (1/8):=by
  unfold endpointPrincipalY
  rw [phase_fugacity_eq_relative_angle]
  exact rank_one_three_eighth_phase

theorem endpoint_principal_Y0_fourth: (endpointPrincipalY 0)^4= -1:=by
  rw [endpoint_principal_Y0,show (4:ℕ)=2*2 by decide,pow_mul,rank_one_eighth_phase_square,Complex.I_sq]

theorem endpoint_principal_Y3_fourth: (endpointPrincipalY 3)^4= -1:=by
  rw [endpoint_principal_Y3,mul_pow,show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,one_mul]
  rw [←endpoint_principal_Y0,endpoint_principal_Y0_fourth]

theorem endpoint_principal_I_inv: I⁻¹= -I:=by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg,Complex.I_mul_I,neg_neg]

theorem endpoint_principal_nonres_of_fourth {r:ℂ}(R:r^4= -1):(-I)*r^7≠1:=by
  intro E
  have A:=congrArg (fun z:ℂ=>z^4) E
  rw [mul_pow,show (-I)^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,neg_sq,Complex.I_sq];norm_num,
    one_mul,←pow_mul, Nat.mul_comm 7 4,pow_mul,R] at A
  norm_num at A

theorem endpoint_principal_lower0_nonres: (-I)*(endpointPrincipalY 0)^7≠1:=
  endpoint_principal_nonres_of_fourth endpoint_principal_Y0_fourth

theorem endpoint_principal_lower1_nonres: (-I)*(endpointPrincipalY 1)^7≠1:=by
  rw [endpoint_principal_Y1,show (7:ℕ)=2*3+1 by decide,pow_succ,pow_mul,Complex.I_sq]
  intro E
  norm_num at E

theorem endpoint_principal_upper2_res: (-I)*((endpointPrincipalY 2)⁻¹)^7=1:=by
  rw [endpoint_principal_Y2,endpoint_principal_I_inv,show (7:ℕ)=2*3+1 by decide,pow_succ,pow_mul,neg_sq,Complex.I_sq]
  norm_num

theorem endpoint_principal_upper3_nonres: (-I)*((endpointPrincipalY 3)⁻¹)^7≠1:=by
  apply endpoint_principal_nonres_of_fourth
  rw [inv_pow,endpoint_principal_Y3_fourth]
  norm_num

theorem endpoint_principal_only_forbidden_candidate:
    rankOneForbiddenActiveRatioCandidates 7 (-I) endpointPrincipalY={-I}:=by
  ext r
  constructor
  · intro R
    obtain ⟨W,T⟩:=mem_filter.mp R
    simp only [rankOneForbiddenRatios,mem_insert,mem_singleton] at W
    rcases W with E|E|E|E
    · subst r;exact False.elim (endpoint_principal_lower0_nonres T)
    · subst r;exact False.elim (endpoint_principal_lower1_nonres T)
    · rw [E,endpoint_principal_Y2,endpoint_principal_I_inv];simp
    · subst r;exact False.elim (endpoint_principal_upper3_nonres T)
  · intro R
    have E:r=(endpointPrincipalY 2)⁻¹:=by simpa only [mem_singleton,endpoint_principal_Y2,endpoint_principal_I_inv] using R
    exact mem_filter.mpr ⟨by simp [rankOneForbiddenRatios,E],by rw [E];exact endpoint_principal_upper2_res⟩

theorem endpoint_principal_lower_doublet_nonzero:rankOneLowerLaurentDoublet endpointPrincipalY (-I)≠0:=by
  have nr:-I≠0:=neg_ne_zero.mpr I_ne_zero
  rw [rank_one_lower_laurent_doublet_eq]
  apply mul_ne_zero
  · intro E
    have Z:endpointPrincipalY 0= -I:=(div_eq_one_iff_eq nr).mp (sub_eq_zero.mp E).symm
    have A:=endpoint_principal_Y0_fourth
    rw [Z,show (-I)^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,neg_sq,Complex.I_sq];norm_num] at A
    norm_num at A
  · intro E
    have Z:endpointPrincipalY 1= -I:=(div_eq_one_iff_eq nr).mp (sub_eq_zero.mp E).symm
    rw [endpoint_principal_Y1] at Z
    have T:=congrArg Complex.im Z
    norm_num at T

theorem endpoint_principal_positive_correction_singleton:
    rankOnePositiveEndpointCorrectionSupport 7 (-I) endpointPrincipalY={-I}:=by
  unfold rankOnePositiveEndpointCorrectionSupport
  rw [endpoint_principal_only_forbidden_candidate]
  exact filter_eq_self.mpr (fun r R=>by rw [mem_singleton.mp R];exact endpoint_principal_lower_doublet_nonzero)

def endpointPrincipalWilsonUpper:Fin 2→Bool:=![false,true]
def endpointPrincipalWilsonWinding:Fin 2→ℤ:=![4,3]

theorem endpoint_principal_wilson_total:∑i:Fin 2,endpointPrincipalWilsonWinding i=(7:ℤ)*(1:ℤ):=by
  norm_num [endpointPrincipalWilsonWinding,Fin.sum_univ_two]

theorem endpoint_principal_wilson_upper:rankOneMultitraceUpperWinding endpointPrincipalWilsonUpper endpointPrincipalWilsonWinding=3:=by
  norm_num [rankOneMultitraceUpperWinding,endpointPrincipalWilsonUpper,endpointPrincipalWilsonWinding,Fin.sum_univ_two]

theorem endpoint_principal_actual_signed_index_nonzero:
    actualAllGenusInsertedIndex (N:=1) (2*1+1) (rankOneUniversalOddFlux 1) (rank_one_universal_odd_flux_balanced 1)
      (phaseFugacity_nonzero rankOneNeutralEndpointPrincipalAngles) (phaseFugacity_balanced rank_one_neutral_endpoint_principal)
      (principalHalfFugacity rankOneNeutralEndpointPrincipalAngles)
      (actualOrbitalMultiTrace (k:=7) (τ:=-I) endpointPrincipalWilsonUpper endpointPrincipalWilsonWinding)≠0:=
  rank_one_positive_endpoint_singleton_nonzero endpointPrincipalWilsonUpper endpointPrincipalWilsonWinding
    (neg_ne_zero.mpr I_ne_zero) (phaseFugacity_nonzero _) (phaseFugacity_balanced rank_one_neutral_endpoint_principal)
    (principal_half_fugacity_valid rank_one_neutral_endpoint_principal) (by decide) endpoint_principal_wilson_total
    (by rw [endpoint_principal_wilson_upper];decide)
    (by rw [endpoint_principal_wilson_upper];decide) endpoint_principal_positive_correction_singleton

#print axioms endpoint_principal_only_forbidden_candidate
#print axioms endpoint_principal_actual_signed_index_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
