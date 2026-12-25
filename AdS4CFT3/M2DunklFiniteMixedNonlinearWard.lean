import AdS4CFT3.M2DunklFiniteShearedCurrents
/-! # Nonlinear M2 Ward identities with every mixed incoming current
Transport the exact finite-rank cubic–pure hierarchy to an arbitrary
formal shear x+tD. The coefficient of every tʲ vanishes on every
spherical state, giving the mixed family with its quantum single trace
and (ordered!) double trace. This is coefficient transport in a
noncommutative polynomial, not an appeal to informal SU(2) covariance. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}

def shearCorrection (N:ℕ)(c:ℂ)(m:ℕ):Polynomial (Endo N):=
  (sigmaTwo c*(((m:ℂ)+3)*(m+2)*(m+1))/4) • formalMeasuredMoment N c m+
    ((3/2:ℂ)*sigmaThree c) • tracePairShear N c m

def cubicWardFamily (N:ℕ)(c:ℂ)(m:ℕ):Polynomial (Endo N):=
  bracket (Polynomial.C (traceMomentum N c 3)) (formalMeasuredMoment N c (m+3))-
    (3*((m:ℂ)+3)) • doubleShear N c (m+2)-shearCorrection N c m

theorem true_shear_correction (c:ℂ)(m:ℕ)(P:Wave N):
    (shearCorrection N c m).coeff 0 P=physicalNonlinear N c m*P:=by
  rw [shearCorrection,Polynomial.coeff_add,Polynomial.coeff_smul,Polynomial.coeff_smul,
    unshifted_pencil,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,pair_shear_at_origin]
  simp only [physicalNonlinear,add_mul,smul_mul_assoc];rfl

theorem law_for_cubic_family (c:ℂ)(m:ℕ):transported (shearGenerator N c) (cubicWardFamily N c m):=by
  have X:=cubic_momentum_transport (N:=N) c
  have Y:=true_pencil_transport (N:=N) c (m+3)
  exact transport_sub (transport_sub (transport_sub (transport_mul X Y) (transport_mul Y X))
    (transport_smul _ (double_shear_law _ _))) (transport_add (transport_smul _ (true_pencil_transport _ _))
      (transport_smul _ (pair_shear_law _ _)))

theorem kernel_at_origin (c:ℂ)(m:ℕ)(P:Wave N)(s:P.IsSymmetric):
    (cubicWardFamily N c m).coeff 0 P=0:=by
  have comm:(bracket (Polynomial.C (traceMomentum N c 3)) (formalMeasuredMoment N c (m+3))).coeff 0=
      bracket (traceMomentum N c 3) (tracePosition N (m+3)):=by
    simp only [bracket,Polynomial.coeff_sub,Polynomial.mul_coeff_zero,Polynomial.coeff_C_zero,unshifted_pencil]
  rw [cubicWardFamily,Polynomial.coeff_sub,Polynomial.coeff_sub,comm,Polynomial.coeff_smul,
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,true_sheared_two,true_shear_correction,
    actual_full_nonlinear_cubic_ward c m P s];abel

theorem complete_mixed_family (c:ℂ)(m j:ℕ)(P:Wave N)(s:P.IsSymmetric):
    (cubicWardFamily N c m).coeff j P=0:=
  all_spherical_coefficients (law_for_cubic_family c m) (generator_preserves_sphere c)
    (kernel_at_origin c m) j P s

/-- Coefficients here are unnormalized binomial-source coefficients.
The usual t_{a,b} equal the corresponding coefficient divided by its
binomial multiplicity. Products of two mixed insertions retain order. -/
def rawMixed (N:ℕ)(c:ℂ)(d j:ℕ):Endo N:=(formalMeasuredMoment N c d).coeff j

theorem two_derivatives_read (c:ℂ)(m j:ℕ):
    (doubleShear N c m).coeff j=
      ((Fintype.card (Places m):ℂ)⁻¹/2*((j:ℂ)+1)*(j+2)) • rawMixed N c (m+2) (j+2):=by
  have right(n:ℕ)(T:Endo N):T*(n:Endo N)=(n:ℂ) • T:=by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_comm]
  rw [doubleShear,Polynomial.coeff_smul,Polynomial.coeff_derivative,Polynomial.coeff_derivative]
  rw [←Nat.cast_succ,←Nat.cast_succ,right,right,smul_smul,smul_smul]
  change _ • rawMixed N c (m+2) (j+2)=_
  congr 1;push_cast;ring

def pairCoefficient (N:ℕ)(c:ℂ)(m j:ℕ):Endo N:=
  ∑s∈range (m+1),(((s:ℂ)+1)*(((m-s:ℕ):ℂ)+1)) •
    (∑z∈Finset.antidiagonal j,rawMixed N c s z.1*rawMixed N c (m-s) z.2)

theorem double_trace_read (c:ℂ)(m j:ℕ):(tracePairShear N c m).coeff j=pairCoefficient N c m j:=by
  simp only [tracePairShear,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,Polynomial.coeff_mul,
    rawMixed,pairCoefficient]

theorem actual_mixed_current_contacts (c:ℂ)(m j:ℕ)(P:Wave N)(s:P.IsSymmetric):
    bracket (traceMomentum N c 3) (rawMixed N c (m+3) j) P=
      (3*((m:ℂ)+3)*((Fintype.card (Places (m+2)):ℂ)⁻¹/2*((j:ℂ)+1)*(j+2))) •
        rawMixed N c (m+4) (j+2) P+
      (sigmaTwo c*(((m:ℂ)+3)*(m+2)*(m+1))/4) • rawMixed N c m j P+
      ((3/2:ℂ)*sigmaThree c) • pairCoefficient N c m j P:=by
  have h:=complete_mixed_family c m j P s
  have comm:(bracket (Polynomial.C (traceMomentum N c 3)) (formalMeasuredMoment N c (m+3))).coeff j=
    bracket (traceMomentum N c 3) (rawMixed N c (m+3) j):=by
    simp only [bracket,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,rawMixed]
  rw [cubicWardFamily,Polynomial.coeff_sub,Polynomial.coeff_sub,comm,Polynomial.coeff_smul,
    two_derivatives_read,shearCorrection,Polynomial.coeff_add,Polynomial.coeff_smul,Polynomial.coeff_smul,
    double_trace_read,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul] at h
  change _-_-(_+_)=0 at h
  unfold rawMixed at h ⊢
  exact sub_eq_zero.mp (by linear_combination h)

#print axioms complete_mixed_family
#print axioms actual_mixed_current_contacts
end AdS4CFT3.M2DunklFinite
