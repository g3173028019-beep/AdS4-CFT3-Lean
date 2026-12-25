import AdS4CFT3.D4FluxActualScalarNullBidegreeCount
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Actual positive-null scalar coefficient basis

At total homogeneous degree n maximal scalar Hopf weight is
equivalent to vanishing negative-null occupations. The literal
monomial basis of the actual Cartesian polynomial coefficient ring
therefore restricts to just these independent exponents. Their
positive half is freely any degree-n four-variable exponent;
transport the true coefficient basis and obtain choose(n+3,3).
This direct basis proof is independent of the heavier scalar/Haar
equivalence bridge and does not assume the eventual spin tensor rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualScalarNullBidegreeCount (split join join_split split_join degree_split weight_split ExDegree4 count4)
open D4FluxActualNullCoframeTransform (positive oddAxis positive_odd plane axis_cases)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def PositiveSupport (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0→∀i:Axis,positive i=false→e i=0

theorem support_iff {n:ℕ} {f:P} (hf:f.IsHomogeneous n):
    PositiveSupport f↔WeightSupport n f:=by
  constructor
  · intro H e he
    have E:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact hf he
    have Z:(split e).2=0:=by
      apply Finsupp.ext
      intro a
      exact H e he (oddAxis a) (positive_odd a)
    rw [weight_split,Z]
    have T:=degree_split e
    rw [Z] at T
    simp at T ⊢
    omega
  · intro H e he i hi
    have E:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact hf he
    have Z: (split e).2=0:=by
      have T:=degree_split e
      have W:=weight_split e
      rw [E] at T
      rw [H e he] at W
      have D:(split e).2.degree=0:=by omega
      exact (Finsupp.degree_eq_zero_iff _).mp D
    have J:=axis_cases i
    simp [hi] at J
    have T:=congrArg (fun x:Fin 4→₀ℕ=>x (plane i)) Z
    simpa [split,J] using T

def posSpace:Submodule ℂ P where
  carrier:={f|PositiveSupport f}
  zero_mem':=by intro e he; simp at he
  add_mem':=by
    intro f g hf hg e he i hi
    by_cases H:e i=0
    · exact H
    · have F:f.coeff e=0:=by by_contra E;exact H (hf e E i hi)
      have G:g.coeff e=0:=by by_contra E;exact H (hg e E i hi)
      rw [MvPolynomial.coeff_add,F,G,zero_add] at he
      exact (he rfl).elim
  smul_mem':=by
    intro a f hf e he i hi
    exact hf e (fun E=>he (by simp [MvPolynomial.coeff_smul,E])) i hi

def nullTop (n:ℕ):Submodule ℂ P:=homogeneousSubmodule Axis ℂ n⊓posSpace
theorem nullTop_mem (n:ℕ) (f:P):
    f∈nullTop n↔f.IsHomogeneous n∧PositiveSupport f:=Iff.rfl


abbrev HelicalExp (n:ℕ):={e:Axis→₀ℕ//e.degree=n∧(split e).2=0}

def exponentEquiv (n:ℕ):HelicalExp n≃ExDegree4 n where
  toFun e:=⟨(split e.val).1,by
    have E:=degree_split e.val
    rw [e.2.1,e.2.2] at E
    simpa using E.symm⟩
  invFun p:=⟨join (p.val,0),by simp [degree_split,split_join,p.2]⟩
  left_inv e:=Subtype.ext (by
    change join ((split e.val).1,0)=e.val
    rw [←e.2.2]
    exact join_split e.val)
  right_inv p:=Subtype.ext (congrArg Prod.fst (split_join (p.val,0)))

instance (n:ℕ):Fintype (HelicalExp n):=Fintype.ofEquiv (ExDegree4 n) (exponentEquiv n).symm

def labels (n:ℕ):Set (Axis→₀ℕ):={e|e.degree=n∧(split e).2=0}

theorem label_monomial (n:ℕ) (e:HelicalExp n):monomial e.val (1:ℂ)∈nullTop n:=by
  apply (nullTop_mem n _).mpr
  have W:polynomialWeight e.val=n:=by
    have E:=degree_split e.val
    rw [e.2.1,e.2.2] at E
    rw [weight_split,e.2.2]
    simp at E ⊢
    exact_mod_cast E.symm
  have H:(monomial e.val (1:ℂ)).IsHomogeneous n:=by
    intro d hd
    have E:d=e.val:=by
      by_contra N
      simp [coeff_monomial,N,Ne.symm N] at hd
    subst d
    change (Finsupp.weight (fun _:Axis=>1)) e.val=n
    rw [←Finsupp.degree_eq_weight_one,e.2.1]
  exact ⟨H,(support_iff H).mpr (fun d hd=>by
    have E:d=e.val:=by by_contra N;simp [coeff_monomial,N,Ne.symm N] at hd
    rwa [E])⟩

theorem null_top_basis_span (n:ℕ):
    nullTop n=Submodule.span ℂ (Set.range (fun e:HelicalExp n=>monomial e.val (1:ℂ))):=by
  apply le_antisymm
  · intro f hf
    have H:=(nullTop_mem _ _).mp hf
    rw [←support_sum_monomial_coeff f]
    apply Submodule.sum_mem
    intro e he
    have N:f.coeff e≠0:=mem_support_iff.mp he
    have W:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact H.1 N
    have Z:(split e).2=0:=by
      apply Finsupp.ext
      intro a
      exact H.2 e N (oddAxis a) (positive_odd a)
    rw [show monomial e (f.coeff e)=f.coeff e • (monomial e 1:P) by
      rw [smul_monomial,smul_eq_mul,mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e,W,Z⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact label_monomial n e

theorem nullTop_rank (n:ℕ):Module.finrank ℂ (nullTop n)=(n+3).choose 3:=by
  have I:LinearIndependent ℂ (fun e:HelicalExp n=>monomial e.val (1:ℂ)):=
    (basisMonomials Axis ℂ).linearIndependent.comp _ Subtype.val_injective
  rw [null_top_basis_span,finrank_span_eq_card I,Fintype.card_congr (exponentEquiv n),count4]

instance nullTopFinite (n:ℕ):FiniteDimensional ℂ (nullTop n):=by
  rw [null_top_basis_span]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))

end D4FluxActualHighestVectorSpinTangentAlgebra
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra.nullTop_rank
