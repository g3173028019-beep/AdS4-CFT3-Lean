import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # Independent four-variable highest-charge tangency algebra

The maximal vector-spinor slot reduction calls for the kernel of
the literal map from four homogeneous scalar polynomials of degree
n to the polynomial Σ X_i f_i of degree n+1. In the independent
four-variable polynomial ring, derive the complete finite rank and
the exact Euler right inverse using Mathlib alone. The physical
null-coframe identification is deliberately a separate theorem;
this core does not assume it and does not merely assign a matching
representation weight multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFourVariableTangencyRankCore
open MvPolynomial

abbrev Axis4:=Fin 4
abbrev P4:=MvPolynomial Axis4 ℂ
abbrev Ex4:=Axis4→₀ℕ
abbrev Label (n:ℕ):={e:Ex4//e.degree=n}

instance (n:ℕ):Fintype (Label n):=Fintype.ofEquiv (Sym Axis4 n) (Sym.equivNatSum Axis4 n)

theorem label_count (n:ℕ):Fintype.card (Label n)=(n+3).choose 3:=by
  let E:Sym Axis4 n≃Label n:=Sym.equivNatSum Axis4 n
  rw [←Fintype.card_congr E,Sym.card_sym_eq_choose,Fintype.card_fin,
    show 4+n-1=n+3 by omega]
  simpa using (Nat.choose_symm (n:=n+3) (k:=n) (by omega)).symm

def space (n:ℕ):Submodule ℂ P4:=homogeneousSubmodule Axis4 ℂ n

theorem space_mem (n:ℕ) (f:P4):f∈space n↔f.IsHomogeneous n:=Iff.rfl

theorem literal_monomial_mem (n:ℕ) (e:Label n):
    (monomial e.val 1:P4)∈space n:=by
  apply (space_mem _ _).mpr
  intro d hd
  have E:d=e.val:=by
    by_contra N
    simp [coeff_monomial,N,Ne.symm N] at hd
  subst d
  change (Finsupp.weight (fun _:Axis4=>1)) e.val=n
  rw [←Finsupp.degree_eq_weight_one,e.2]

theorem space_span (n:ℕ):
    space n=Submodule.span ℂ (Set.range (fun e:Label n=>monomial e.val (1:ℂ))) :=by
  apply le_antisymm
  · intro f hf
    have H:=(space_mem _ _).mp hf
    rw [←support_sum_monomial_coeff f]
    apply Submodule.sum_mem
    intro e he
    have E:e.degree=n:=by
      rw [Finsupp.degree_eq_weight_one]
      exact H (mem_support_iff.mp he)
    rw [show monomial e (f.coeff e)=f.coeff e • (monomial e 1:P4) by
      rw [smul_monomial,smul_eq_mul,mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e,E⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact literal_monomial_mem n e

instance space_finite (n:ℕ):FiniteDimensional ℂ (space n):=by
  rw [space_span]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))

theorem exact_space_rank (n:ℕ):Module.finrank ℂ (space n)=(n+3).choose 3:=by
  have I:LinearIndependent ℂ (fun e:Label n=>monomial e.val (1:ℂ)):=
    (basisMonomials Axis4 ℂ).linearIndependent.comp _ Subtype.val_injective
  rw [space_span,finrank_span_eq_card I,label_count]

def multiplyCoordinate (n:ℕ) (a:Axis4):space n→ₗ[ℂ]space (n+1) where
  toFun f:=⟨X a*f.val,(space_mem _ _).mpr (by
    rw [Nat.add_comm]
    exact (isHomogeneous_X _ _).mul ((space_mem _ _).mp f.2))⟩
  map_add' f g:=Subtype.ext (mul_add _ _ _)
  map_smul' a f:=Subtype.ext (mul_smul_comm _ _ _)

def partialCoordinate (n:ℕ) (a:Axis4):space (n+1)→ₗ[ℂ]space n where
  toFun f:=⟨pderiv a f.val,(space_mem _ _).mpr (by
    simpa only [Nat.add_sub_cancel] using ((space_mem _ _).mp f.2).pderiv)⟩
  map_add' f g:=Subtype.ext (map_add (pderiv a) _ _)
  map_smul' r f:=Subtype.ext ((pderiv a).map_smul _ _)

def tangent (n:ℕ):(Axis4→space n)→ₗ[ℂ]space (n+1) where
  toFun w:=∑a:Axis4,multiplyCoordinate n a (w a)
  map_add' f g:=by simp [Finset.sum_add_distrib]
  map_smul' a f:=by simp [Finset.smul_sum]

def eulerRightInverse (n:ℕ):space (n+1)→ₗ[ℂ](Axis4→space n):=
  LinearMap.pi (fun a=>((n:ℂ)+1)⁻¹ • partialCoordinate n a)

theorem exact_right_inverse (n:ℕ) (f:space (n+1)):
    tangent n (eulerRightInverse n f)=f:=by
  apply Subtype.ext
  change (∑a:Axis4,X a*(((n:ℂ)+1)⁻¹ • pderiv a f.val))=_
  rw [show (∑a:Axis4,X a*(((n:ℂ)+1)⁻¹ • pderiv a f.val))=
      ((n:ℂ)+1)⁻¹ • (∑a:Axis4,X a*pderiv a f.val) by
    simp only [mul_smul_comm,Finset.smul_sum]]
  have E:=((space_mem _ _).mp f.2).sum_X_mul_pderiv
  rw [←Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one] at E
  rw [E,smul_smul,inv_mul_cancel₀ (by exact_mod_cast (by omega:n+1≠0)),one_smul]

theorem tangent_surj (n:ℕ):Function.Surjective (tangent n):=
  fun f=>⟨eulerRightInverse n f,exact_right_inverse n f⟩

theorem exact_kernel_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.ker (tangent n))=
      4*(n+3).choose 3-(n+4).choose 3:=by
  have E:=(tangent n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tangent_surj n),finrank_top,exact_space_rank,
    Module.finrank_pi_fintype] at E
  have T:(n+4).choose 3+Module.finrank ℂ (LinearMap.ker (tangent n))=
      4*(n+3).choose 3:=by
    simpa [exact_space_rank,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_assoc] using E
  omega

end AdS4CFT3.D4FluxActualFourVariableTangencyRankCore
#print axioms AdS4CFT3.D4FluxActualFourVariableTangencyRankCore.exact_right_inverse
#print axioms AdS4CFT3.D4FluxActualFourVariableTangencyRankCore.exact_kernel_rank
