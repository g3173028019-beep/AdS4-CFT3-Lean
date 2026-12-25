import Mathlib
/-! # Finite spectral isolation by actual moment windows

A finite nonzero eigenvalue spectrum need not have coherent
first power sum. Nevertheless one nonzero eigenvalue λ can
be isolated exactly from a finite window of consecutive
*normalized* moments by a polynomial projector. Repeated
identical eigenvalues are kept with their actual positive
integer multiplicity. This controls phase cancellation at
fixed spectrum as the moment order grows, without assuming
simple eigenvalues or estimating the root separation.

For the normalized spectrum z_i=w_i/λ, the polynomial
 P(X)=Π_{i:z_i≠1}(X-z_i)/(1-z_i)
satisfies P(1)=1 and P(z_i)=0 whenever z_i≠1. Therefore
 Σ_{j≤deg P} P_j Σ_i z_i^(p+j) = #{i:z_i=1}
for every natural p. This identity supplies a rigorous
noncancellation window and, for |λ| maximal, the spectral
radius via the limsup of power sums. Its coefficients may
be highly large when eigenvalues are close; nothing about
a rank-dependent or fixed-moment-order limit follows from
this identity alone. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {I:Type*}[Fintype I]

def universalNormalizedSpectrum (w:I→ℂ)(ell:ℂ):I→ℂ:=fun i=>w i/ell

def universalOneSpectralFilter(z:I→ℂ):ℂ[X]:=
  ∏i∈(univ.filter (fun i=>z i≠1)),C ((1-z i)⁻¹)*(X-C (z i))

theorem universal_one_spectral_filter_eval_one(z:I→ℂ):
    (universalOneSpectralFilter z).eval 1=1:=by
  unfold universalOneSpectralFilter
  rw [eval_prod]
  apply prod_eq_one
  intro i hi
  have N:1-z i≠0:=sub_ne_zero.mpr ((mem_filter.mp hi).2).symm
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  exact inv_mul_cancel₀ N

theorem universal_one_spectral_filter_eval_other(z:I→ℂ)(i:I)(h:z i≠1):
    (universalOneSpectralFilter z).eval (z i)=0:=by
  unfold universalOneSpectralFilter
  rw [eval_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _,h⟩) (by simp)

theorem universal_one_spectral_filter_eval(z:I→ℂ)(i:I):
    (universalOneSpectralFilter z).eval (z i)=if z i=1 then 1 else 0:=by
  split_ifs with h
  · rw [h,universal_one_spectral_filter_eval_one]
  · exact universal_one_spectral_filter_eval_other z i h

theorem universal_one_spectral_filter_degree_le(z:I→ℂ):
    (universalOneSpectralFilter z).natDegree≤(univ.filter (fun i=>z i≠1)).card:=by
  unfold universalOneSpectralFilter
  calc
    _≤∑i∈univ.filter (fun i=>z i≠1),(C ((1-z i)⁻¹)*(X-C (z i))).natDegree:=natDegree_prod_le _ _
    _≤∑i∈univ.filter (fun i=>z i≠1),1:=by
      apply sum_le_sum
      intro i hi
      calc
        _≤(C ((1-z i)⁻¹)).natDegree+(X-C (z i)).natDegree:=natDegree_mul_le
        _≤1:=by simp
    _=_:=by simp

def universalFinitePowerMoment(z:I→ℂ)(p:ℕ):ℂ:=∑i:I,(z i)^p

def universalEigenvalueOneMultiplicity(z:I→ℂ):ℕ:=(univ.filter (fun i=>z i=1)).card

theorem universal_normalized_power_moment(z:I→ℂ)(ell:ℂ)(nell:ell≠0)(p:ℕ):
    universalFinitePowerMoment (universalNormalizedSpectrum z ell) p=
      universalFinitePowerMoment z p/ell^p:=by
  unfold universalFinitePowerMoment universalNormalizedSpectrum
  simp_rw [div_pow]
  rw [Finset.sum_div]

theorem universal_spectral_filter_exact_window(z:I→ℂ)(p:ℕ):
    let P:=universalOneSpectralFilter z
    ∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j)=
      (universalEigenvalueOneMultiplicity z:ℂ):=by
  let P:=universalOneSpectralFilter z
  change (∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j))=_
  unfold universalFinitePowerMoment
  simp_rw [mul_sum]
  rw [sum_comm]
  have E(i:I):(∑j∈range (P.natDegree+1),P.coeff j*(z i)^(p+j))=
      (z i)^p*P.eval (z i):=by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [E,show ∀i:I,P.eval (z i)=if z i=1 then 1 else 0 from universal_one_spectral_filter_eval z]
  have H(i:I):(z i)^p*(if z i=1 then 1 else 0)=if z i=1 then (1:ℂ) else 0:=by
    split_ifs with h <;>simp [h]
  simp_rw [H]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem universal_spectral_filter_coefficient_mass_positive(z:I→ℂ):
    let P:=universalOneSpectralFilter z
    0<∑j∈range (P.natDegree+1),‖P.coeff j‖:=by
  let P:=universalOneSpectralFilter z
  change 0<∑j∈range (P.natDegree+1),‖P.coeff j‖
  have E:P.eval 1=1:=universal_one_spectral_filter_eval_one z
  have Eval:(∑j∈range (P.natDegree+1),P.coeff j)=1:=by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)] at E
    simpa using E
  have L:‖∑j∈range (P.natDegree+1),P.coeff j‖≤∑j∈range (P.natDegree+1),‖P.coeff j‖:=norm_sum_le _ _
  rw [Eval,norm_one] at L
  linarith

theorem universal_spectral_filter_window_bound(z:I→ℂ)(p:ℕ)(a:ℝ)
    (A:∀j∈range ((universalOneSpectralFilter z).natDegree+1),‖universalFinitePowerMoment z (p+j)‖≤a):
    (universalEigenvalueOneMultiplicity z:ℝ)≤a*∑j∈range ((universalOneSpectralFilter z).natDegree+1),
      ‖(universalOneSpectralFilter z).coeff j‖:=by
  let P:=universalOneSpectralFilter z
  have E:=universal_spectral_filter_exact_window z p
  change (∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j))=(universalEigenvalueOneMultiplicity z:ℂ) at E
  calc
    _=‖∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j)‖:=by rw [E,Complex.norm_natCast]
    _≤∑j∈range (P.natDegree+1),‖P.coeff j*universalFinitePowerMoment z (p+j)‖:=norm_sum_le _ _
    _≤∑j∈range (P.natDegree+1),a*‖P.coeff j‖:=by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,mul_comm a]
      exact mul_le_mul_of_nonneg_left (A j hj) (norm_nonneg _)
    _=_:=by rw [mul_sum]

theorem universal_spectral_filter_window_nonzero(z:I→ℂ)(i:I)(h:z i=1)(p:ℕ):
    ∃j∈range ((universalOneSpectralFilter z).natDegree+1),
      (universalEigenvalueOneMultiplicity z:ℝ)/(∑d∈range ((universalOneSpectralFilter z).natDegree+1),
        ‖(universalOneSpectralFilter z).coeff d‖)≤‖universalFinitePowerMoment z (p+j)‖:=by
  let P:=universalOneSpectralFilter z
  let C:=∑d∈range (P.natDegree+1),‖P.coeff d‖
  have cp:0<C:=universal_spectral_filter_coefficient_mass_positive z
  have mp:0<universalEigenvalueOneMultiplicity z:=Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  by_contra! E
  have H:=universal_spectral_filter_exact_window z p
  change (∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j))=(universalEigenvalueOneMultiplicity z:ℂ) at H
  have Bound:‖∑j∈range (P.natDegree+1),P.coeff j*universalFinitePowerMoment z (p+j)‖≤
      ∑j∈range (P.natDegree+1),‖P.coeff j*universalFinitePowerMoment z (p+j)‖:=norm_sum_le _ _
  have Exists:∃j∈range (P.natDegree+1),0<‖P.coeff j‖:=by
    by_contra! Q
    have S:C≤0:=sum_nonpos Q
    linarith
  have Strict:(∑j∈range (P.natDegree+1),‖P.coeff j*universalFinitePowerMoment z (p+j)‖)<
      ∑j∈range (P.natDegree+1),‖P.coeff j‖*((universalEigenvalueOneMultiplicity z:ℝ)/C):=by
    apply sum_lt_sum
    · intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (E j hj).le (norm_nonneg _)
    · obtain ⟨j,hj,jp⟩:=Exists
      refine ⟨j,hj,?_⟩
      rw [norm_mul]
      exact mul_lt_mul_of_pos_left (E j hj) jp
  rw [H,Complex.norm_natCast] at Bound
  rw [←sum_mul] at Strict
  change _<C*((universalEigenvalueOneMultiplicity z:ℝ)/C) at Strict
  have V:C*((universalEigenvalueOneMultiplicity z:ℝ)/C)=(universalEigenvalueOneMultiplicity z:ℝ):=by field_simp [cp.ne']
  rw [V] at Strict
  exact (not_lt_of_ge Bound) Strict

#print axioms universal_spectral_filter_exact_window
#print axioms universal_spectral_filter_window_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
