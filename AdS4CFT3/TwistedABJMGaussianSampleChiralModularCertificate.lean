import AdS4CFT3.TwistedABJMGaussianSampleLocalization
import AdS4CFT3.TwistedABJMRankThreeLevelOneSymbolicResultant
import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
/-! # Exact small-field certificates of the two isolated-square resultants

Reduce the Gaussian rational sample's actual universal
quartic and degree-six secondary polynomial modulo 101.
Both inequivalent orientations have explicit short Bezout
certificates in the prime field, with the genuine quartic
and secondary degrees 4 and 6. Their modular resultants
are nonzero by coprimality. Resultants commute with the
localized Gaussian residue map and with the injective
complex map, lifting modular nonvanishing to the exact
complex sample without numerical determinant evaluation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial

local instance : Fact (Nat.Prime 101):=⟨by decide⟩

def gaussianQuarticMod0:(ZMod 101)[X]:=
  C 21*X^4-C 14*X^3-C 33*X^2+C 37*X+C 9
def gaussianSecondaryMod0:(ZMod 101)[X]:=
  -C 22*X^6+C 28*X^5+X^4+C 24*X^3+X^2-C 4*X+C 45
def gaussianQuarticMod1:(ZMod 101)[X]:=
  -C 16*X^4+C 37*X^3-C 25*X^2-C 36*X+C 9
def gaussianSecondaryMod1:(ZMod 101)[X]:=
  -C 22*X^6+C 14*X^5+C 21*X^4+C 10*X^3+C 2*X^2-C 39*X+C 45

theorem mod101_polynomial_eq_of_eleven_evals(p q:(ZMod 101)[X])
    (hp:p.natDegree≤10)(hq:q.natDegree≤10)
    (H:∀i:Fin 11,p.eval (i.val:ZMod 101)=q.eval (i.val:ZMod 101)):p=q:=by
  by_contra ne
  have nz:p-q≠0:=sub_ne_zero.mpr ne
  let f:=fun i:Fin 11=>(i.val:ZMod 101)
  let Z:Finset (ZMod 101):=Finset.univ.image f
  have inj:Function.Injective f:=by
    intro i j E
    have T:=congrArg ZMod.val E
    change ((i.val:ℕ):ZMod 101).val=((j.val:ℕ):ZMod 101).val at T
    rw [ZMod.val_natCast_of_lt (show i.val<101 by omega),
      ZMod.val_natCast_of_lt (show j.val<101 by omega)] at T
    exact Fin.ext T
  have card:Z.card=11:=by simp [Z,Finset.card_image_of_injective _ inj]
  have S:Z.val⊆(p-q).roots:=by
    intro a ha
    have H':a∈Z:=ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp H'
    apply (mem_roots nz).mpr
    change (p-q).eval (i.val:ZMod 101)=0
    rw [eval_sub,H i,sub_self]
  have C:=card_le_degree_of_subset_roots S
  have D: (p-q).natDegree≤10:=(natDegree_sub_le p q).trans (max_le hp hq)
  omega

theorem gaussian_mod_quartic_zero:
    levelOneQuarticGeneric gaussianSampleResidueFlavors=gaussianQuarticMod0:=by
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold levelOneQuarticGeneric;compute_degree!
  · unfold gaussianQuarticMod0;compute_degree!
  · intro i
    unfold levelOneQuarticGeneric gaussianQuarticMod0
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_secondary_zero:
    levelOneSecondaryGeneric gaussianSampleResidueFlavors=gaussianSecondaryMod0:=by
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold levelOneSecondaryGeneric levelOneGenericAN levelOneGenericAD levelOneGenericBN0 levelOneGenericBD levelOneGenericCN0 levelOneGenericCD
    compute_degree!
  · unfold gaussianSecondaryMod0;compute_degree!
  · intro i
    unfold levelOneSecondaryGeneric levelOneGenericAN levelOneGenericAD levelOneGenericBN0 levelOneGenericBD levelOneGenericCN0 levelOneGenericCD gaussianSecondaryMod0
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_quartic_one:
    levelOneQuarticGeneric (orientDoublets gaussianSampleResidueFlavors true false)=gaussianQuarticMod1:=by
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold levelOneQuarticGeneric;compute_degree!
  · unfold gaussianQuarticMod1;compute_degree!
  · intro i
    unfold levelOneQuarticGeneric gaussianQuarticMod1
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_secondary_one:
    levelOneSecondaryGeneric (orientDoublets gaussianSampleResidueFlavors true false)=gaussianSecondaryMod1:=by
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold levelOneSecondaryGeneric levelOneGenericAN levelOneGenericAD levelOneGenericBN0 levelOneGenericBD levelOneGenericCN0 levelOneGenericCD
    compute_degree!
  · unfold gaussianSecondaryMod1;compute_degree!
  · intro i
    unfold levelOneSecondaryGeneric levelOneGenericAN levelOneGenericAD levelOneGenericBN0 levelOneGenericBD levelOneGenericCN0 levelOneGenericCD gaussianSecondaryMod1
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_zero_bezout: IsCoprime gaussianQuarticMod0 gaussianSecondaryMod0:=by
  refine ⟨C 38*X^5-C 3*X^4-C 25*X^3+C 6*X^2-C 42*X-C 30,
    -C 28*X^3-C 3*X^2-C 6*X+C 15,?_⟩
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold gaussianQuarticMod0 gaussianSecondaryMod0
    compute_degree!
  · simp
  · intro i
    unfold gaussianQuarticMod0 gaussianSecondaryMod0
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_one_bezout: IsCoprime gaussianQuarticMod1 gaussianSecondaryMod1:=by
  refine ⟨C 14*X^5-C 16*X^4-C 12*X^3-C 37*X^2-C 5*X-C 19,
    -X^3+C 7*X^2-C 26*X+C 33,?_⟩
  apply mod101_polynomial_eq_of_eleven_evals
  · unfold gaussianQuarticMod1 gaussianSecondaryMod1
    compute_degree!
  · simp
  · intro i
    unfold gaussianQuarticMod1 gaussianSecondaryMod1
    simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_C,eval_X,eval_one]
    fin_cases i<;>decide

theorem gaussian_mod_zero_resultant_nonzero:
    (levelOneQuarticGeneric gaussianSampleResidueFlavors).resultant
      (levelOneSecondaryGeneric gaussianSampleResidueFlavors) 4 6≠0:=by
  rw [gaussian_mod_quartic_zero,gaussian_mod_secondary_zero]
  have A:gaussianQuarticMod0.natDegree=4:=by unfold gaussianQuarticMod0;compute_degree!<;>decide
  have B:gaussianSecondaryMod0.natDegree=6:=by unfold gaussianSecondaryMod0;compute_degree!<;>decide
  simpa only [A,B] using Polynomial.resultant_ne_zero _ _ gaussian_mod_zero_bezout

theorem gaussian_mod_one_resultant_nonzero:
    (levelOneQuarticGeneric (orientDoublets gaussianSampleResidueFlavors true false)).resultant
      (levelOneSecondaryGeneric (orientDoublets gaussianSampleResidueFlavors true false)) 4 6≠0:=by
  rw [gaussian_mod_quartic_one,gaussian_mod_secondary_one]
  have A:gaussianQuarticMod1.natDegree=4:=by unfold gaussianQuarticMod1;compute_degree!<;>decide
  have B:gaussianSecondaryMod1.natDegree=6:=by unfold gaussianSecondaryMod1;compute_degree!<;>decide
  simpa only [A,B] using Polynomial.resultant_ne_zero _ _ gaussian_mod_one_bezout

theorem gaussian_localized_resultant_map_nonzero(Y:Fin 4→GaussianSampleLocalized)
    (R:(levelOneQuarticGeneric (gaussianLocalizedResidue∘Y)).resultant
      (levelOneSecondaryGeneric (gaussianLocalizedResidue∘Y)) 4 6≠0):
    (levelOneQuarticGeneric (gaussianLocalizedComplex∘Y)).resultant
      (levelOneSecondaryGeneric (gaussianLocalizedComplex∘Y)) 4 6≠0:=by
  rw [←levelOneQuarticGeneric_map,←levelOneSecondaryGeneric_map,resultant_map_map]
  intro E
  have Z:(levelOneQuarticGeneric Y).resultant (levelOneSecondaryGeneric Y) 4 6=0:=
    gaussianLocalizedComplex_injective (by rw [map_zero];exact E)
  apply R
  rw [←levelOneQuarticGeneric_map,←levelOneSecondaryGeneric_map,resultant_map_map,Z,map_zero]

theorem gaussian_complex_zero_resultant_nonzero:
    (levelOneQuarticGeneric (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors)).resultant
      (levelOneSecondaryGeneric (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors)) 4 6≠0:=by
  apply gaussian_localized_resultant_map_nonzero
  rw [gaussian_sample_mod_flavors]
  exact gaussian_mod_zero_resultant_nonzero

theorem gaussian_complex_one_resultant_nonzero:
    (levelOneQuarticGeneric (orientDoublets (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors) true false)).resultant
      (levelOneSecondaryGeneric (orientDoublets (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors) true false)) 4 6≠0:=by
  have H:orientDoublets (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors) true false=
      gaussianLocalizedComplex∘orientDoublets gaussianSampleLocalizedFlavors true false:=by
    funext i;fin_cases i<;>rfl
  rw [H]
  apply gaussian_localized_resultant_map_nonzero
  have G:gaussianLocalizedResidue∘orientDoublets gaussianSampleLocalizedFlavors true false=
      orientDoublets (gaussianLocalizedResidue∘gaussianSampleLocalizedFlavors) true false:=by
    funext i;fin_cases i<;>rfl
  rw [G,gaussian_sample_mod_flavors]
  exact gaussian_mod_one_resultant_nonzero

#print axioms gaussian_complex_zero_resultant_nonzero
#print axioms gaussian_complex_one_resultant_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
