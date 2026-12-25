import AdS4CFT3.D4FluxActualCartesianSpinHopfReflection
import AdS4CFT3.D4FluxActualFourPlaneHopfReflectionGeometry
import AdS4CFT3.D4FluxActualHolomorphicFockPhysicalFischer

/-! # Actual unitary Hopf reflection of the geometric Weyl Haar fields

The true Cartesian Spin reflection evaluates to the actual
orientation-preserving real sphere reflection composed with the
fixed signed complementary Fock permutation. Both factors preserve
the actual Haar Hermitian pairing. Thus the physical local angular
reflection is an isometry on the actual continuous Weyl fields
and their genuine Haar embeddings. No guessed representation
unitarity or proportionality of integration measures is needed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinHopfReflectionHaar
open D4FluxActualCartesianSpinHopfReflection (reflectCart cart_apply)
open D4FluxActualNullSpinHopfReflection (reflect_apply)
open D4FluxActualFockHopfReflection (mirrorKet mirrorSign mirror_involution)
open D4FluxActualNullSpinHopfReflection (reflectNull)
open D4FluxActualSpinNullCharacter (toNull toCart)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_C)
open D4FluxActualFourPlaneHopfReflectionGeometry (mirrorPoly mirrorPull swap_actual mirrorPoly_pull mirror_pull_pair)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxActualOrdinaryHaarRankFromFischer (continuousHaar)
open D4FluxActualHolomorphicFockPhysicalFischer (continuousHaar_pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem reflected_component (f:F) (b:Bool) (s:Ket):
    reflectCart f b s=(mirrorSign b s:ℂ) • mirrorPoly (f b (mirrorKet s)):=by
  rw [cart_apply]
  change polynomialTransform (reflectNull (toNull f) b s)=_
  rw [reflect_apply,map_mul,poly_C]
  change C (mirrorSign b s:ℂ)*polynomialTransform (rename _ (polynomialInverse (f b (mirrorKet s))))=_
  rw [swap_actual,smul_eq_C_mul]

theorem reflected_field (f:F) (b:Bool) (s:Ket):
    evaluated b (reflectCart f) s=(mirrorSign b s:ℂ) • mirrorPull (evaluated b f (mirrorKet s)):=by
  unfold evaluated
  rw [reflected_component,map_smul,mirrorPoly_pull]

theorem mirror_sign_norm (b:Bool) (s:Ket):
    star (mirrorSign b s:ℂ)*(mirrorSign b s:ℂ)=1:=by
  unfold mirrorSign
  split_ifs <;>norm_num

def mirrorKetEquiv:Ket≃Ket where
  toFun:=mirrorKet
  invFun:=mirrorKet
  left_inv:=mirror_involution
  right_inv:=mirror_involution

theorem actual_Haar_field_reflection (b:Bool) (f g:F):
    fieldPair (evaluated b (reflectCart f)) (evaluated b (reflectCart g))=
      fieldPair (evaluated b f) (evaluated b g):=by
  unfold fieldPair
  calc
    _=∑s:Ket,D4FluxRealSphereRotationalGreen.pair (evaluated b f (mirrorKet s)) (evaluated b g (mirrorKet s)):=by
      apply Finset.sum_congr rfl
      intro s _
      rw [reflected_field,reflected_field,pairing_smul_left,pairing_smul_right,
        ←mul_assoc,mirror_sign_norm,one_mul,mirror_pull_pair]
    _=_:=Equiv.sum_comp mirrorKetEquiv (fun s:Ket=>D4FluxRealSphereRotationalGreen.pair (evaluated b f s) (evaluated b g s))

theorem actual_Hilbert_reflection (b:Bool) (f g:F):
    inner ℂ (continuousHaar (evaluated b (reflectCart f))) (continuousHaar (evaluated b (reflectCart g)))=
      inner ℂ (continuousHaar (evaluated b f)) (continuousHaar (evaluated b g)):=by
  rw [continuousHaar_pair,continuousHaar_pair,actual_Haar_field_reflection]

end AdS4CFT3.D4FluxActualSpinHopfReflectionHaar
#print axioms AdS4CFT3.D4FluxActualSpinHopfReflectionHaar.actual_Hilbert_reflection
