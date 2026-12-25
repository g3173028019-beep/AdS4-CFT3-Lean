import AdS4CFT3.M2DunklFiniteCubicAnomaly
import AdS4CFT3.M2DunklFinitePolarizedMoments
/-! # Matching the protected cubic period to the M2 trace convention
At ε₁=1 the two-parameter scalar predicted by (2.11), d=3,
is (3/2)(σ₂ N+σ₃ N²). Both terms are kept. Comparing the actually
derived operators determines ε₂ to be c or −1−c at N≥2, but cannot
choose between these branches. Rank one does not measure this period.
No abstract equality of sphere traces is assumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def sigmaTwo (e:ℂ):ℂ:=1+e+e^2
def sigmaThree (e:ℂ):ℂ:= -e*(1+e)
def paperCubic (N:ℕ)(e:ℂ):ℂ:=(3/2:ℂ)*(sigmaTwo e*(N:ℂ)+sigmaThree e*(N:ℂ)^2)

theorem current_position_pure (c:ℂ)(m:ℕ):
    protectedMoment N c 1 0 m=tracePosition N m:=by
  rw [position_trace_is_operator_sum];simp [protectedMoment,pencil]

theorem current_momentum_pure (c:ℂ)(m:ℕ):
    protectedMoment N c 0 1 m=traceMomentum N c m:=by simp [protectedMoment,pencil,traceMomentum]

theorem quartic_is_polarized (c:ℂ):
    protectedMoment N c 1 1 4+protectedMoment N c 1 (-1) 4-
       2*protectedMoment N c 1 0 4-2*protectedMoment N c 0 1 4=2*sixTrace N c:=by
  have pp(i:Fin N):pencil c 1 1 i=coordinate i+D c i:=by simp [pencil]
  have pm(i:Fin N):pencil c 1 (-1) i=coordinate i-D c i:=by simp [pencil,sub_eq_add_neg];module
  have px(i:Fin N):pencil c 1 0 i=coordinate i:=by simp [pencil]
  have pd(i:Fin N):pencil c 0 1 i=D c i:=by simp [pencil]
  simp only [protectedMoment,pp,pm,px,pd,sixTrace,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  exact genuine_quartic_coefficient (D c i) (coordinate i)

theorem period_reflection (e:ℂ):
    sigmaTwo (-1-e)=sigmaTwo e ∧ sigmaThree (-1-e)=sigmaThree e:=by
  constructor <;>simp only [sigmaTwo,sigmaThree] <;>ring

theorem physical_period_difference (N:ℕ)(c e:ℂ):
    trueCubicAnomaly N c-paperCubic N e=
     (-(3/2:ℂ)*(N:ℂ)*((N:ℂ)-1))*((c-e)*(1+c+e)):=by
  unfold trueCubicAnomaly anomalyBase paperCubic sigmaTwo sigmaThree;ring

theorem nonlinear_period_branches (n:2≤N)(c e:ℂ):
    trueCubicAnomaly N c=paperCubic N e ↔ e=c ∨ e= -1-c:=by
  have nz:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have no:(N:ℂ)≠1:=by exact_mod_cast (show N≠1 by omega)
  have k:(-(3/2:ℂ)*(N:ℂ)*((N:ℂ)-1))≠0:=mul_ne_zero (mul_ne_zero (by norm_num) nz) (sub_ne_zero.mpr no)
  rw [←sub_eq_zero,physical_period_difference,mul_eq_zero]
  simp only [k,false_or,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inl h.symm
    · right;linear_combination h
  · rintro (h|h)
    · exact Or.inl h.symm
    · right;rw [h];ring

theorem paper_cubic_operator (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    bracket (protectedMoment N c 0 1 3) (protectedMoment N c 1 0 3) P-
      (9:ℂ) • mixedTwoTwo N c P=paperCubic N c • P:=by
  rw [current_position_pure,current_momentum_pure,actual_nonlinear_cubic_ward c P inv]
  have h:=physical_period_difference N c c
  simp only [sub_self,zero_mul,mul_zero] at h
  rw [sub_eq_zero.mp h]

theorem rank_one_has_no_cubic_period (c e:ℂ):trueCubicAnomaly 1 c=paperCubic 1 e:=by
  rw [←sub_eq_zero,physical_period_difference];norm_num

/-- The spherical period fixed by the N=2 massless row gives the
well-defined σ₂=3/4, σ₃=1/4 specialization, without asserting that
every microscopic higher-rank sphere state chooses that period. -/
theorem rank_two_critical_period : sigmaTwo (-(1/2:ℂ))=3/4 ∧ sigmaThree (-(1/2:ℂ))=1/4:=by
  norm_num [sigmaTwo,sigmaThree]

#print axioms quartic_is_polarized
#print axioms nonlinear_period_branches
#print axioms paper_cubic_operator
end AdS4CFT3.M2DunklFinite
