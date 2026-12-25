import AdS4CFT3.M2HiggsRankTwoGradedQuotient
import AdS4CFT3.M2HiggsRankTwoGeometricLayer
import Mathlib.LinearAlgebra.TensorProduct.Pi
/-! # Complexification of the measured quantum layers on the actual A₁ cone
The real localization operator representation and the complex
holomorphic cone are compared by an explicit scalar-extension
equivalence, on every grade. The identification preserves individual
physical coefficients on pure tensors. -/
noncomputable section
open scoped TensorProduct
namespace AdS4CFT3.M2HiggsRankTwoPBW
open Finset MvPolynomial M2HiggsRankTwo M2HiggsMixedTrace

def holomorphicRows (n:ℕ):(Fin (2*n+1)→ℂ)→ₗ[ℂ]Functions 2 where
  toFun v:=∑r:Fin (2*n+1),v r • evenMonomial n r
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by simp [Finset.smul_sum,smul_smul]

def holomorphicConeLayer (n:ℕ):Submodule ℂ (Functions 2):=Submodule.span ℂ (Set.range (evenMonomial n))

theorem holomorphic_coefficient (n:ℕ)(v:Fin (2*n+1)→ℂ)(r:Fin (2*n+1)):
    (slice (holomorphicRows n v)).coeff (geometricIndex n r)=v r:=by
  have expression:slice (holomorphicRows n v)=∑j:Fin (2*n+1),monomial (geometricIndex n j) (v j):=by
    change slice (∑j:Fin (2*n+1),v j • evenMonomial n j)=_
    rw [map_sum]
    apply Finset.sum_congr rfl;intro j _
    rw [map_smul,evenMonomial,map_mul,map_pow,map_pow,read_gap,read_gap,Algebra.smul_def]
    change C (v j)*((X false)^_*(X true)^_)=_
    rw [←mul_assoc,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one];rfl
  rw [expression,coeff_sum,Finset.sum_eq_single r]
  · simp [coeff_monomial]
  · intro j _ ne
    have dif:geometricIndex n r≠geometricIndex n j:=fun e=>ne.symm (indices_separate n e)
    simp [coeff_monomial,dif]
  · simp

theorem independent_complex_rows (n:ℕ):Function.Injective (holomorphicRows n):=by
  intro v w eq;funext r
  exact (holomorphic_coefficient n v r).symm.trans
    ((congrArg (fun p=>(slice p).coeff (geometricIndex n r)) eq).trans (holomorphic_coefficient n w r))

theorem full_complex_homogeneous_range (n:ℕ):LinearMap.range (holomorphicRows n)=holomorphicConeLayer n:=by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (∑r:Fin (2*n+1),v r • evenMonomial n r)∈holomorphicConeLayer n
    exact Submodule.sum_mem _ (fun r _=>(holomorphicConeLayer n).smul_mem (v r) (Submodule.subset_span ⟨r,rfl⟩))
  · apply Submodule.span_le.mpr;rintro _ ⟨r,rfl⟩
    use (fun j=>if j=r then 1 else 0)
    change (∑j:Fin (2*n+1),((if j=r then 1 else 0):ℂ) • evenMonomial n j)=_
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ ne;simp [ne]
    · simp

def complexForms (n:ℕ):(Fin (2*n+1)→ℂ)≃ₗ[ℂ]holomorphicConeLayer n:=by
  let f: (Fin (2*n+1)→ℂ)→ₗ[ℂ]holomorphicConeLayer n:=
    (holomorphicRows n).codRestrict _ (fun v=>(full_complex_homogeneous_range n) ▸ ⟨v,rfl⟩)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro v w eq;exact independent_complex_rows n (congrArg Subtype.val eq)
  · intro P;have mem:P.val∈LinearMap.range (holomorphicRows n):=by rw [full_complex_homogeneous_range];exact P.property
    obtain ⟨v,h⟩:=mem;exact ⟨v,Subtype.ext h⟩

def measuredRows (l:ℝ)(n:ℕ):physicalGradedSpace l n≃ₗ[ℝ](Fin (2*n+1)→ℝ):=
  LinearEquiv.ofBijective (physicalGradedSpace l n).subtype ⟨Subtype.val_injective,fun v=>by
    obtain ⟨A,e⟩:=intrinsic_onto l n v
    exact ⟨⟨v,⟨A,e⟩⟩,rfl⟩⟩

def complex_quantum_layer (l:ℝ)(n:ℕ):
    (ℂ ⊗[ℝ] physicalGradedSpace l n)≃ₗ[ℂ]holomorphicConeLayer n:=
  ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) (measuredRows l n)).trans
    (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (2*n+1)))).trans (complexForms n)

theorem complex_quantum_layer_pure (l:ℝ)(n:ℕ)(z:ℂ)(v:physicalGradedSpace l n):
    (complex_quantum_layer l n (z ⊗ₜ[ℝ] v)).val=holomorphicRows n (fun r=>(v.val r:ℂ)*z):=by
  change holomorphicRows n (TensorProduct.piScalarRight ℝ ℂ ℂ _ (TensorProduct.AlgebraTensorModule.congr _ _ (z ⊗ₜ[ℝ] v)))=_
  rw [TensorProduct.AlgebraTensorModule.congr_tmul,TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  rfl

#print axioms complex_quantum_layer
#print axioms complex_quantum_layer_pure
end AdS4CFT3.M2HiggsRankTwoPBW

