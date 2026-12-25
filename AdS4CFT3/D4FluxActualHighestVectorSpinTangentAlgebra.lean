import AdS4CFT3.D4FluxActualHighestNullScalarBasis
import AdS4CFT3.D4FluxActualPureFockSupportSelection
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # The actual holomorphic coefficient tangent kernel at maximum spin charge

The highest scalar coefficient polynomials are precisely homogeneous
null polynomials with no occupation in a negative complex direction.
Their true Cartesian images are the previously proved maximal scalar
Haar space. Contraction of a vector of four positive-slot highest
polynomials with its null coordinate is multiplication and summation
in those four variables. The actual Euler identity provides an exact
right inverse, via positive null derivatives divided by N+1.

This computes the genuine highest-slot tangency kernel independently
of a representation-table character dimension; the later vector-spin
coframe theorem identifies this linear map with the actual ambient
transverse spinor-vector contraction.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra
open D4FluxActualPureFockSupportSelection (derivative_zero_iff)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport exact_actual_charge exact_null_charge)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualScalarNullBidegreeCount (split eo degree_split weight_split)
open D4FluxActualNullCoframeTransform (positive evenAxis oddAxis positive_even positive_odd polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem X_pos_support (a:Fin 4) {f:P} (h:PositiveSupport f):PositiveSupport (X (evenAxis a)*f):=by
  intro e he i hi
  have J:i≠evenAxis a:=by
    intro E;rw [E,positive_even] at hi;contradiction
  rw [coeff_X_mul'] at he
  by_cases K:evenAxis a∈e.support
  · rw [if_pos K] at he
    have E:=h (e-Finsupp.single (evenAxis a) 1) he i hi
    simpa [Finsupp.tsub_apply,Finsupp.single_apply,J] using E
  · simp [K] at he

theorem deriv_pos_support (i:Axis) {f:P} (h:PositiveSupport f):PositiveSupport (pderiv i f):=by
  intro e he j hj
  rw [coeff_pderiv] at he
  have H:f.coeff (e+Finsupp.single i 1)≠0:=fun E=>he (by rw [E,zero_mul])
  have Q:=h _ H j hj
  simp only [Finsupp.add_apply] at Q
  omega

theorem derivative_negative_zero (i:Axis) {f:P} (H:positive i=false) (h:PositiveSupport f):
    pderiv i f=0:=(derivative_zero_iff i f).mpr (fun e he=>h e he i H)

def mulPositive (n:ℕ) (a:Fin 4):nullTop n→ₗ[ℂ]nullTop (n+1) where
  toFun f:=⟨X (evenAxis a)*f.val,by
    have H:=(nullTop_mem n f.val).mp f.2
    apply (nullTop_mem _ _).mpr
    refine ⟨?_,X_pos_support a H.2⟩
    rw [Nat.add_comm]
    exact (isHomogeneous_X _ _).mul H.1⟩
  map_add' f g:=Subtype.ext (mul_add _ _ _)
  map_smul' a f:=Subtype.ext (mul_smul_comm _ _ _)

def positiveDerivative (n:ℕ) (a:Fin 4):nullTop (n+1)→ₗ[ℂ]nullTop n where
  toFun f:=⟨pderiv (evenAxis a) f.val,by
    have H:=(nullTop_mem (n+1) f.val).mp f.2
    apply (nullTop_mem _ _).mpr
    exact ⟨by simpa only [Nat.add_sub_cancel] using H.1.pderiv,deriv_pos_support _ H.2⟩⟩
  map_add' f g:=Subtype.ext (map_add (pderiv (evenAxis a)) _ _)
  map_smul' a f:=Subtype.ext ((pderiv (evenAxis a)).map_smul _ _)

def tangent (n:ℕ):(Fin 4→nullTop n)→ₗ[ℂ]nullTop (n+1) where
  toFun f:=∑a:Fin 4,mulPositive n a (f a)
  map_add' f g:=by simp [Finset.sum_add_distrib]
  map_smul' a f:=by simp [Finset.smul_sum]

theorem positive_euler (n:ℕ) (f:nullTop (n+1)):
    (∑a:Fin 4,X (evenAxis a)*pderiv (evenAxis a) f.val)=((n:ℂ)+1) • f.val:=by
  have H:=(nullTop_mem (n+1) f.val).mp f.2
  have E:=H.1.sum_X_mul_pderiv
  rw [←Equiv.sum_comp eo (fun i:Axis=>X i*pderiv i f.val),Fintype.sum_sum_type] at E
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr] at E
  have Z (a:Fin 4):pderiv (oddAxis a) f.val=0:=
    derivative_negative_zero _ (positive_odd a) H.2
  simp only [Z,mul_zero,Finset.sum_const_zero,add_zero] at E
  rw [←Nat.cast_smul_eq_nsmul ℂ] at E
  simpa only [Nat.cast_add,Nat.cast_one] using E

theorem tangent_surjective (n:ℕ):Function.Surjective (tangent n):=by
  intro f
  refine ⟨fun a=>((n:ℂ)+1)⁻¹ • positiveDerivative n a f,?_⟩
  apply Subtype.ext
  change (∑a:Fin 4,X (evenAxis a)*(((n:ℂ)+1)⁻¹ • pderiv (evenAxis a) f.val))=_
  simp only [mul_smul_comm,←Finset.smul_sum,positive_euler,smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (by omega:n+1≠0)),one_smul]

theorem exact_tangent_kernel_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.ker (tangent n))+(n+4).choose 3=
      4*(n+3).choose 3:=by
  have E:=LinearMap.finrank_range_add_finrank_ker (tangent n)
  rw [LinearMap.range_eq_top.mpr (tangent_surjective n),finrank_top,nullTop_rank,
    Module.finrank_pi_fintype] at E
  simpa [nullTop_rank,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_assoc,add_comm] using E

end D4FluxActualHighestVectorSpinTangentAlgebra
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra.exact_tangent_kernel_rank
