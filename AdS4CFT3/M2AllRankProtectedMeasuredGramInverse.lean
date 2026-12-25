import AdS4CFT3.M2AllRankProtectedRealizedProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-!
# The exact finite-N measured Hermitian Gram is invertible on every basis

The genuine averaged edge weights fix the Hermitian form. In any
basis of the measured (radical-quotiented) space, the associated
finite Gram matrix is nonsingular: its kernel would give a true
zero norm. This is a constructive linear-equivalence statement
and keeps the actual localized norm, without a free-field or
Schur-orthogonality assumption.
-/
noncomputable section
open scoped Classical
open Finset
open AdS4CFT3.M2AllRankTraceGram
namespace AdS4CFT3.M2AllRankMeasuredGramInverse
variable {N n:ℕ}

theorem measured_hermitian (A B:RealizedProtected N n):
    star (measuredFeaturePair A B)=measuredFeaturePair B A:=by
  unfold measuredFeaturePair
  rw [star_div₀,star_natCast,star_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [star_mul',star_star]
  rw [show star (averagedEdgeWeight v:ℂ)=(averagedEdgeWeight v:ℂ) from Complex.conj_ofReal _]
  ring

def measuredAgainst (A:RealizedProtected N n):RealizedProtected N n→ₗ[ℂ]ℂ where
  toFun B:=measuredFeaturePair A B
  map_add' B C:=by
    unfold measuredFeaturePair
    have E(v:EdgeWord N n):((B+C).val v)=B.val v+C.val v:=rfl
    simp_rw [E,mul_add,sum_add_distrib,add_div]
  map_smul' z B:=by
    unfold measuredFeaturePair
    have E(v:EdgeWord N n):((z • B).val v)=z*B.val v:=rfl
    simp only [E,smul_eq_mul,RingHom.id_apply]
    have H:(∑v:EdgeWord N n,(averagedEdgeWeight v:ℂ)*star (A.val v)*(z*B.val v))=
        z*(∑v:EdgeWord N n,(averagedEdgeWeight v:ℂ)*star (A.val v)*B.val v):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      ring
    rw [H,mul_div_assoc]

variable {I:Type*} [Fintype I]

def measuredReadout (b:Module.Basis I ℂ (RealizedProtected N n)):
    RealizedProtected N n→ₗ[ℂ](I→ℂ) where
  toFun A i:=measuredFeaturePair (b i) A
  map_add' A B:=funext (fun i=>(measuredAgainst (b i)).map_add A B)
  map_smul' z A:=funext (fun i=>(measuredAgainst (b i)).map_smul z A)

lemma measured_readout_injective (b:Module.Basis I ℂ (RealizedProtected N n)):
    Function.Injective (measuredReadout b):=by
  apply (injective_iff_map_eq_zero _).2
  intro A H
  have Z(i:I):measuredAgainst A (b i)=0:=by
    change measuredFeaturePair A (b i)=0
    rw [←measured_hermitian]
    have E:measuredFeaturePair (b i) A=0:=congrFun H i
    rw [E,star_zero]
  have E:=congrArg (measuredAgainst A) (b.sum_equivFun A)
  simp only [map_sum,map_smul,Z,smul_zero,sum_const_zero] at E
  exact (measured_feature_positive A).2.mp E.symm

def actualGramMap (b:Module.Basis I ℂ (RealizedProtected N n)):(I→ℂ)→ₗ[ℂ](I→ℂ):=
  (measuredReadout b).comp b.equivFun.symm.toLinearMap

theorem actual_gram_entries (b:Module.Basis I ℂ (RealizedProtected N n)) (c:I→ℂ) (i:I):
    actualGramMap b c i=∑j:I,measuredFeaturePair (b i) (b j)*c j:=by
  change measuredAgainst (b i) (b.equivFun.symm c)=_
  rw [b.equivFun_symm_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  change c j*measuredFeaturePair (b i) (b j)=_
  ring

theorem actual_gram_injective (b:Module.Basis I ℂ (RealizedProtected N n)):
    Function.Injective (actualGramMap b):=
  (measured_readout_injective b).comp b.equivFun.symm.injective

def actualGramEquiv (b:Module.Basis I ℂ (RealizedProtected N n)):(I→ℂ)≃ₗ[ℂ](I→ℂ):=
  LinearEquiv.ofBijective (actualGramMap b)
    ⟨actual_gram_injective b,LinearMap.injective_iff_surjective.mp (actual_gram_injective b)⟩

theorem actual_gram_inverse_unique (b:Module.Basis I ℂ (RealizedProtected N n)) (v:I→ℂ):
    ∃!c:I→ℂ,∀i:I,∑j:I,measuredFeaturePair (b i) (b j)*c j=v i:=by
  refine ⟨(actualGramEquiv b).symm v,?_,?_⟩
  · intro i
    rw [←actual_gram_entries]
    exact congrFun ((actualGramEquiv b).apply_symm_apply v) i
  · intro c H
    apply (actualGramEquiv b).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact (actual_gram_entries b c i).trans (H i)

end AdS4CFT3.M2AllRankMeasuredGramInverse
