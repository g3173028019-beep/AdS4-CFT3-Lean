import AdS4CFT3.MellinOddKKBandLimitedDescendant
import AdS4CFT3.MellinOddKKDescendantColumnProfile
/-!
# Highest surviving Newton marker of the original radial shell

The lowest physical wave samples the marked polynomial at zero
Taylor displacement. In a non-clipped shell M≥2D, only its
highest possible outer marker j=2D remains. Its exact coefficient
is the top forward difference of the genuine degree-2D column
profile, including the binomial multiplicity and the original
Pochhammer normalization.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveTopMark
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile polynomial evaluate)
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

theorem affine_left (z:ℚ):(C z+X).natDegree=1 ∧ (C z+X).leadingCoeff=1:=by
  rw [add_comm]
  exact ⟨natDegree_X_add_C z,(monic_X_add_C z).leadingCoeff⟩

theorem affine_right (z:ℚ):(C z-X).natDegree=1 ∧ (C z-X).leadingCoeff= -1:=by
  rw [show C z-X= -(X-C z) by ring,natDegree_neg,leadingCoeff_neg]
  exact ⟨natDegree_X_sub_C z,by rw [(monic_X_sub_C z).leadingCoeff]⟩

theorem top_polynomial {z:ℚ} (hz:0<z) (M D:ℕ):
    (polynomial z M D).natDegree=2*D ∧
      (polynomial z M D).leadingCoeff=(-1:ℚ)^D/(poch z D)^2:=by
  let L:ℚ[X]:=(ascPochhammer ℚ D).comp (C z+X)
  let R:ℚ[X]:=(ascPochhammer ℚ D).comp (C (z+M)-X)
  have LH:=affine_left z
  have RH:=affine_right (z+M)
  have LD:L.natDegree=D:=by unfold L;rw [natDegree_comp,ascPochhammer_natDegree,LH.1,mul_one]
  have RD:R.natDegree=D:=by unfold R;rw [natDegree_comp,ascPochhammer_natDegree,RH.1,mul_one]
  have LC:L.leadingCoeff=1:=by unfold L;rw [leadingCoeff_comp (by rw [LH.1];norm_num),
    (monic_ascPochhammer ℚ D).leadingCoeff,ascPochhammer_natDegree,LH.2,one_pow,one_mul]
  have RC:R.leadingCoeff=(-1:ℚ)^D:=by unfold R;rw [leadingCoeff_comp (by rw [RH.1];norm_num),
    (monic_ascPochhammer ℚ D).leadingCoeff,ascPochhammer_natDegree,RH.2,one_mul]
  have L0:L≠0:=by intro E;rw [E] at LC;norm_num at LC
  have R0:R≠0:=by intro E;rw [E] at RC;exact (pow_ne_zero D (by norm_num:(-1:ℚ)≠0)) (by simpa using RC.symm)
  have Z:(poch z D)^2≠0:=pow_ne_zero _ (positive hz _).ne'
  change (C ((poch z D)^2)⁻¹*(L*R)).natDegree=2*D ∧
    (C ((poch z D)^2)⁻¹*(L*R)).leadingCoeff=(-1:ℚ)^D/(poch z D)^2
  constructor
  · rw [natDegree_C_mul (inv_ne_zero Z),natDegree_mul L0 R0,LD,RD];omega
  · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,LC,RC]
    ring

theorem top_delta {z:ℚ} (hz:0<z) (M D:ℕ):
    delta (profile z M D) (2*D)=(-1:ℚ)^D*((2*D).factorial:ℚ)/(poch z D)^2:=by
  have E:=top_polynomial hz M D
  have T:=congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial (polynomial z M D)) (0:ℚ)
  rw [E.1,fwdDiff_iter_eq_sum_shift,E.2] at T
  simp only [Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,nsmul_one,zero_add,zsmul_eq_mul,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,evaluate] at T
  unfold delta
  linear_combination T

theorem exact {z:ℚ} (hz:0<z) (M D:ℕ):
    coeff M D (2*D) z=(-1:ℚ)^D*(M.descFactorial (2*D):ℚ)/(poch z D)^2:=by
  unfold coeff
  rw [top_delta hz]
  have C:((M.descFactorial (2*D):ℕ):ℚ)=((2*D).factorial:ℚ)*(M.choose (2*D):ℚ):=by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M (2*D)
  rw [C];ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKLowestWaveTopMark
