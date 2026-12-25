import AdS4CFT3.TwistedABJMGaussianUnitSampleIndependence
import Mathlib.RingTheory.Localization.Away.Basic
/-! # Common-denominator Gaussian localization and finite residue map

The explicit four-flavor rational unit sample uses common
denominator 1105=5·13·17. Localize the Gaussian integers
only at this denominator. It embeds injectively into ℂ and
admits reduction modulo 101 by i↦10 because the denominator
is invertible there. The exact four residue values are
(49,64,65,23). Thus any nonzero modular polynomial
resultant arising from these rational parameters is a
certificate that the original complex value is nonzero,
without floating point or reconstruction of gigantic
rational Bezout coefficients. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

def gaussianSampleDenom:GaussianInt:=1105
def gaussianSampleNumerators:Fin 4→GaussianInt:=![⟨663,884⟩,⟨425,1020⟩,⟨975,520⟩,⟨-943,-576⟩]
abbrev GaussianSampleLocalized:=Localization.Away gaussianSampleDenom

local instance : Fact (Nat.Prime 101):=⟨by decide⟩

def gaussianResidue101:GaussianInt→+*ZMod 101:=Zsqrtd.lift ⟨10,by decide⟩

theorem gaussianComplexDenom:GaussianInt.toComplex gaussianSampleDenom=(1105:ℂ):=by
  unfold gaussianSampleDenom
  exact map_natCast GaussianInt.toComplex 1105

theorem gaussianResidueDenom:gaussianResidue101 gaussianSampleDenom=(95:ZMod 101):=by decide

def gaussianLocalizedComplex:GaussianSampleLocalized→+*ℂ:=
  IsLocalization.Away.lift gaussianSampleDenom (g:=GaussianInt.toComplex)
    (isUnit_iff_ne_zero.mpr (by rw [gaussianComplexDenom];norm_num))

def gaussianLocalizedResidue:GaussianSampleLocalized→+*ZMod 101:=
  IsLocalization.Away.lift gaussianSampleDenom (g:=gaussianResidue101)
    (isUnit_iff_ne_zero.mpr (by rw [gaussianResidueDenom];decide))

theorem gaussianLocalizedComplex_algebraMap(a:GaussianInt):
    gaussianLocalizedComplex (algebraMap GaussianInt GaussianSampleLocalized a)=GaussianInt.toComplex a:=by
  unfold gaussianLocalizedComplex
  exact IsLocalization.Away.lift_eq _ _ _

theorem gaussianLocalizedResidue_algebraMap(a:GaussianInt):
    gaussianLocalizedResidue (algebraMap GaussianInt GaussianSampleLocalized a)=gaussianResidue101 a:=by
  unfold gaussianLocalizedResidue
  exact IsLocalization.Away.lift_eq _ _ _

theorem gaussianLocalizedComplex_injective:Function.Injective gaussianLocalizedComplex:=by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers gaussianSampleDenom) gaussianLocalizedComplex).mpr
  intro a b
  constructor
  · intro H
    exact congrArg gaussianLocalizedComplex H
  · intro H
    rw [gaussianLocalizedComplex_algebraMap,gaussianLocalizedComplex_algebraMap] at H
    exact congrArg (algebraMap GaussianInt GaussianSampleLocalized) (GaussianInt.toComplex_injective H)

theorem gaussianLocalizedComplex_inverse:
    gaussianLocalizedComplex (IsLocalization.Away.invSelf gaussianSampleDenom:GaussianSampleLocalized)=(1105:ℂ)⁻¹:=by
  have H:=congrArg gaussianLocalizedComplex
    (IsLocalization.Away.mul_invSelf (S:=GaussianSampleLocalized) gaussianSampleDenom)
  rw [map_mul,gaussianLocalizedComplex_algebraMap,gaussianComplexDenom,map_one] at H
  apply mul_left_cancel₀ (show (1105:ℂ)≠0 by norm_num)
  rw [H,mul_inv_cancel₀ (by norm_num : (1105:ℂ)≠0)]

theorem gaussianLocalizedResidue_inverse:
    gaussianLocalizedResidue (IsLocalization.Away.invSelf gaussianSampleDenom:GaussianSampleLocalized)=(84:ZMod 101):=by
  have H:=congrArg gaussianLocalizedResidue
    (IsLocalization.Away.mul_invSelf (S:=GaussianSampleLocalized) gaussianSampleDenom)
  rw [map_mul,gaussianLocalizedResidue_algebraMap,gaussianResidueDenom,map_one] at H
  apply mul_left_cancel₀ (show (95:ZMod 101)≠0 by decide)
  rw [H]
  decide

def gaussianSampleLocalizedFlavors:Fin 4→GaussianSampleLocalized:=fun i=>
  algebraMap GaussianInt GaussianSampleLocalized (gaussianSampleNumerators i)*
    IsLocalization.Away.invSelf gaussianSampleDenom

def gaussianSampleResidueFlavors:Fin 4→ZMod 101:=![49,64,65,23]

theorem gaussian_sample_mod_flavors:
    (gaussianLocalizedResidue∘gaussianSampleLocalizedFlavors)=gaussianSampleResidueFlavors:=by
  funext i
  unfold Function.comp gaussianSampleLocalizedFlavors
  rw [map_mul,gaussianLocalizedResidue_algebraMap,gaussianLocalizedResidue_inverse]
  fin_cases i<;>decide

theorem gaussian_sample_complex_flavors:
    (gaussianLocalizedComplex∘gaussianSampleLocalizedFlavors)=
    ![3/5+4/5*I,5/13+12/13*I,15/17+8/17*I,-943/1105-576/1105*I]:=by
  funext i
  unfold Function.comp gaussianSampleLocalizedFlavors
  rw [map_mul,gaussianLocalizedComplex_algebraMap,gaussianLocalizedComplex_inverse]
  fin_cases i <;>apply Complex.ext <;>
    norm_num [gaussianSampleNumerators,GaussianInt.toComplex_def,Complex.mul_re,Complex.mul_im,
      Complex.inv_re,Complex.inv_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

#print axioms gaussianLocalizedComplex_injective
#print axioms gaussian_sample_mod_flavors
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
