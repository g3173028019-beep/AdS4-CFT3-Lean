import AdS4CFT3.D4FluxActualTransverseRankFromScalarFischer
import AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer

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
set_option maxHeartbeats 150000

def componentField (n:ℕ) (i:Axis):FiniteSource n→ₗ[ℂ]Field:=
  LinearMap.pi fun s=>evalPoly.toLinearMap.comp (entry n (i,s))

theorem componentField_apply (n:ℕ) (v:FiniteSource n) (i:Axis) (s:Ket):
    componentField n i v s=evalPoly ((v s).1 i):=rfl

def positiveSphereHaar (b:Bool) (n:ℕ):FiniteSource n→ₗ[ℂ]Hilbert:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm.toLinearMap.comp
    (LinearMap.pi fun x=>embed.toLinearMap.comp ((LinearMap.proj x.2).comp
      ((normalMap b).comp (componentField n x.1))))

theorem positive_coords (b:Bool) (n:ℕ) (v:FiniteSource n) (x:Axis×Ket):
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (positiveSphereHaar b n v)) x=
      embed (normalLift b (componentField n x.1 v) x.2):=by
  change ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)) ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm (fun x=>embed (normalLift b (componentField n x.1 v) x.2)))) x=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem positiveHaar_inj (b:Bool) (n:ℕ):Function.Injective (positiveSphereHaar b n):=by
  intro v w E
  apply Haar_injective n
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).injective
  funext x
  have H:normalLift b (componentField n x.1 v)=normalLift b (componentField n x.1 w):=by
    funext s
    apply embed_inj
    have Q:=congrArg (fun z:Hilbert=>(PiLp.continuousLinearEquiv 2 ℂ
      (fun _:Axis×Ket=>HilbScalar) z) (x.1,s)) E
    simpa only [positive_coords] using Q
  have J:=normal_inj b H
  rw [sphereHaar_coords,sphereHaar_coords]
  have Q:=congrFun J x.2
  rw [componentField_apply,componentField_apply] at Q
  rw [Q]


end D4FluxActualPositiveTransverseHaarRank
#print axioms AdS4CFT3.D4FluxActualPositiveTransverseHaarRank.positiveHaar_inj
