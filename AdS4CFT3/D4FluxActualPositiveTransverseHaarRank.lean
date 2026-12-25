import AdS4CFT3.D4FluxActualPositiveTransverseHaarMap

/-! # True positive transverse spherical field image and exact rank

The actual finite homogeneous transverse kernel has its
fixed-Weyl Haar image from the preceding real polynomial
evaluation. The positive RS branch normal-multiplies the
opposite input chirality on each ambient vector component.
This is the genuine pointwise real-normal Clifford
transform, with inverse by applying the opposite chiral
normal transformation.

Construct its actual physical Haar linear map directly
from the finite vector×Fock source. Continuous functions
are faithfully embedded by full Haar support; the
reversible normal transform cannot lose a nonzero TT
coefficient. Thus both actual signed transverse angular
field images have the exact newly derived polynomial
rank in every positive degree. The local RS differential
eigen-jet and FR Dirac equations are the previously
proved operator inputs.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualPositiveTransverseHaarRank
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert FiniteSource entry sphereHaar sphereHaar_coords Haar_injective TTlayer)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualTransverseRankFromScalarFischer (actual_Haar_transverse_rank coexactEquiv actual_kernel_rank)
open D4FluxActualOrdinaryHaarRankFromFischer (normalMap normal_inj)
open D4FluxActualRealScalarSpinGradientNorm (Field normalLift)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereAngularMeasure (HilbScalar embed embed_inj)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualFermionLevelArithmetic (transversePolynomial)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def positiveTTmap (b:Bool) (p:ℕ):transverseSource (!b) p→ₗ[ℂ]Hilbert:=
  (positiveSphereHaar b p).comp (transverseSource (!b) p).subtype
theorem positiveTTmap_inj (b:Bool) (p:ℕ):Function.Injective (positiveTTmap b p):=
  (positiveHaar_inj b p).comp Subtype.val_injective

def transverseLayer (b:Bool) (p:ℕ) (s:Bool):Submodule ℂ Hilbert:=
  if s then LinearMap.range (positiveTTmap b p) else TTlayer b p
theorem true_transverse_Haar_rank (b:Bool) (p:ℕ) (s:Bool) (hp:0<p):
    (Module.finrank ℂ (transverseLayer b p s):ℚ)=transversePolynomial p:=by
  cases s
  · change (Module.finrank ℂ (TTlayer b p):ℚ)=transversePolynomial p
    exact actual_Haar_transverse_rank b p hp
  · change (Module.finrank ℂ (LinearMap.range (positiveTTmap b p)):ℚ)=transversePolynomial p
    rw [LinearMap.finrank_range_of_inj (positiveTTmap_inj b p),(coexactEquiv (!b) p).finrank_eq,
      actual_kernel_rank (!b) p hp]

end D4FluxActualPositiveTransverseHaarRank
#print axioms AdS4CFT3.D4FluxActualPositiveTransverseHaarRank.true_transverse_Haar_rank
