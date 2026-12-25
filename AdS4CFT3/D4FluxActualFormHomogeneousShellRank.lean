import AdS4CFT3.D4FluxActualAmbientHodgeDeRham
import AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Sym.Card

/-! # True joint polynomial/exterior homogeneous shells are finite-dimensional

The actual ambient tensor product has its genuine monomial times
ordered exterior basis. The differential Euler operator and actual
exterior number operator are simultaneously diagonal on precisely
this basis. Thus an arbitrary tensor satisfying both homogeneous
operator equations has basis support exactly in the two indicated
integer degrees. The full shell has rank
choose(n+7,7)·choose(8,p), before any harmonic or closed constraints.
This is the concrete finite-dimensional domain needed for the
four-piece true differential Fischer decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormHomogeneousShellRank
open D4FluxAmbientFormOscillator (Axis End euler degree compose_apply)
open D4FluxActualAmbientExteriorForms (P A Form actual xP_apply pP_apply left_tmul right_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualAmbientHodgeDeRham (degree_right)
open D4FluxActualExteriorGradeParity (number_basis)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem closedCoclosed closed_mem)
open MvPolynomial TensorProduct
open scoped TensorProduct
abbrev Ex:=Axis→₀ℕ
abbrev Index:=Ex×S
def tensorBasis:Module.Basis Index ℂ Form:=(MvPolynomial.basisMonomials Axis ℂ).tensorProduct exbasis
theorem basis_apply (i:Index):tensorBasis i=monomial i.1 1⊗ₜ[ℂ]exbasis i.2:=by
  rw [tensorBasis,Module.Basis.tensorProduct_apply',MvPolynomial.coe_basisMonomials]
theorem mono_euler (i:Ex):
    (∑j:Axis,X j*pderiv j (monomial i (1:ℂ)))=(i.degree:ℂ) • monomial i 1:=by
  simp only [X_mul_pderiv_monomial,←Finset.sum_smul,←Finsupp.degree_eq_sum]
  rw [Nat.cast_smul_eq_nsmul]
theorem euler_basis (i:Index):euler actual (tensorBasis i)=(i.1.degree:ℂ) • tensorBasis i:=by
  rw [basis_apply,euler,compose_apply]
  simp only [actual,left_tmul,xP_apply,pP_apply,←TensorProduct.sum_tmul]
  rw [mono_euler,TensorProduct.smul_tmul']
theorem degree_basis (i:Index):degree actual (tensorBasis i)=(i.2.card:ℂ) • tensorBasis i:=by
  rw [degree_right,basis_apply,right_tmul,number_basis,TensorProduct.tmul_smul]

theorem diagonal_coeff (L:End Form) (weight:Index→ℂ) (H:∀i,L (tensorBasis i)=weight i • tensorBasis i)
    (T:Form) (i:Index):tensorBasis.repr (L T) i=weight i*tensorBasis.repr T i:=by
  have E:(tensorBasis.coord i).comp L=weight i • tensorBasis.coord i:=by
    apply tensorBasis.ext
    intro j
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,H,map_smul,Module.Basis.coord_apply,
      Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
    split_ifs with h
    · subst j;rfl
    · simp
  exact DFunLike.congr_fun E T
theorem euler_coeff (T:Form) (i:Index):
    tensorBasis.repr (euler actual T) i=(i.1.degree:ℂ)*tensorBasis.repr T i:=
  diagonal_coeff _ _ euler_basis T i
theorem degree_coeff (T:Form) (i:Index):
    tensorBasis.repr (degree actual T) i=(i.2.card:ℂ)*tensorBasis.repr T i:=
  diagonal_coeff _ _ degree_basis T i

def labels (n p:ℕ):Set Index:={i|i.1.degree=n∧i.2.card=p}
theorem shell_eq_span (n p:ℕ):homogeneous actual (n:ℂ) (p:ℂ)=Submodule.span ℂ (tensorBasis '' labels n p):=by
  apply le_antisymm
  · intro T HT
    have H:=(homogeneous_mem actual _ _ _).mp HT
    apply tensorBasis.mem_span_image.mpr
    intro i hi
    have hn:tensorBasis.repr T i≠0:=Finsupp.mem_support_iff.mp hi
    have E:=congrArg (fun x:Form=>tensorBasis.repr x i) H.1
    have F:=congrArg (fun x:Form=>tensorBasis.repr x i) H.2
    change tensorBasis.repr (euler actual T) i=tensorBasis.repr ((n:ℂ) • T) i at E
    change tensorBasis.repr (degree actual T) i=tensorBasis.repr ((p:ℂ) • T) i at F
    rw [euler_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
    rw [degree_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at F
    exact ⟨by exact_mod_cast (mul_right_cancel₀ hn E),by exact_mod_cast (mul_right_cancel₀ hn F)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply (homogeneous_mem actual _ _ _).mpr
    exact ⟨by rw [euler_basis,hi.1],by rw [degree_basis,hi.2]⟩

abbrev ExDegree (n:ℕ):={e:Ex//e.degree=n}
instance (n:ℕ):Fintype (ExDegree n):=Fintype.ofEquiv (Sym Axis n) (Sym.equivNatSum Axis n)
abbrev Shell (n p:ℕ):=ExDegree n×Set.powersetCard Axis p
def shellIndex (n p:ℕ):Shell n p→Index:=fun i=>(i.1.1,i.2.1)
theorem shellIndex_inj (n p:ℕ):Function.Injective (shellIndex n p):=by
  rintro ⟨e,s⟩ ⟨f,t⟩ H
  exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H))
theorem image_labels (n p:ℕ):tensorBasis '' labels n p=Set.range (tensorBasis ∘ shellIndex n p):=by
  ext T
  constructor
  · rintro ⟨⟨e,s⟩,hs,rfl⟩
    exact ⟨(⟨e,hs.1⟩,⟨s,hs.2⟩),rfl⟩
  · rintro ⟨⟨e,s⟩,rfl⟩
    exact ⟨(e.1,s.1),⟨e.2,s.2⟩,rfl⟩
theorem shell_span (n p:ℕ):homogeneous actual (n:ℂ) (p:ℂ)=
    Submodule.span ℂ (Set.range (tensorBasis ∘ shellIndex n p)):=by
  rw [shell_eq_span,image_labels]
instance homogeneous_finite (n p:ℕ):Module.Finite ℂ (homogeneous actual (n:ℂ) (p:ℂ)):=by
  rw [shell_span]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))
theorem exponent_count (n:ℕ):Fintype.card (ExDegree n)=(n+7).choose 7:=by
  let E:Sym Axis n≃ExDegree n:=Sym.equivNatSum Axis n
  rw [←Fintype.card_congr E,Sym.card_sym_eq_choose,show Fintype.card Axis=8 by decide,
    show 8+n-1=n+7 by omega]
  simpa using (Nat.choose_symm (n:=n+7) (k:=n) (by omega)).symm
theorem exterior_count (p:ℕ):Fintype.card (Set.powersetCard Axis p)=(8:ℕ).choose p:=by
  simpa [Nat.card_eq_fintype_card] using (Set.powersetCard.card (α:=Axis) (n:=p))
theorem shell_rank (n p:ℕ):Module.finrank ℂ (homogeneous actual (n:ℂ) (p:ℂ))=
    (n+7).choose 7*(8:ℕ).choose p:=by
  rw [shell_span,finrank_span_eq_card (tensorBasis.linearIndependent.comp _ (shellIndex_inj n p)),
    Fintype.card_prod,exponent_count,exterior_count]

instance closed_finite (n p:ℕ):Module.Finite ℂ (closedCoclosed actual (n:ℂ) (p:ℂ)):=by
  letI:Module.Finite ℂ (homogeneous actual (n:ℂ) (p:ℂ)):=homogeneous_finite n p
  have H:closedCoclosed actual (n:ℂ) (p:ℂ)≤homogeneous actual (n:ℂ) (p:ℂ):=by
    intro T h
    exact (homogeneous_mem actual _ _ _).mpr ((closed_mem actual _ _ _).mp h).1.1
  exact Submodule.finiteDimensional_of_le H

end D4FluxActualFormHomogeneousShellRank
#print axioms AdS4CFT3.D4FluxActualFormHomogeneousShellRank.shell_eq_span
#print axioms AdS4CFT3.D4FluxActualFormHomogeneousShellRank.shell_rank
