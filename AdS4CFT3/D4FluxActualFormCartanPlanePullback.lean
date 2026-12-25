import AdS4CFT3.D4FluxActualFormCartanBasis
import AdS4CFT3.D4FluxActualFormCartanPurePullback

/-! # Actual independent geometric rotation pullback on polynomial exterior forms

The genuine polynomial rotation of one real coordinate
plane and the genuine exterior action of that plane's
real covector matrix define the original ambient form
pullback. It is diagonal in the original null tensor
basis with exactly the independently determined
Cartan weight (scalar occupation plus exterior indices).
The actual evaluation intertwines literal rotation of
the sphere point and the real exterior slot turn.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanPlanePullback
open D4FluxActualFormCartanBasis (formPlaneWeight exteriorPlaneWeight planeWordWeight sorted_plane_word)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualScalarPlaneCoefficient (plane_monomial_rotation)
open D4FluxActualScalarPlaneRotation (planePoly planePoint planePoly_eval)
open D4FluxActualNullFormBasisCharge (covector null_exterior_word)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge)
open D4FluxActualAmbientExteriorForms (P A Form)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (nullTensorBasis nullTensor_apply nullExbasis polynomialTransform nullCov)
open D4FluxActualAmbientFormEvaluation (evaluate)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxAmbientFormOscillator (Axis End)
open MvPolynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

abbrev planeExteriorTurn:=D4FluxActualFormCartanPurePullback.planeExteriorTurn

theorem plane_exterior_null (a:Fin 4) (t:ℝ) (i:Axis):
    planeExteriorTurn a t (covector i)=phase (slotPlaneWeight a i) t • covector i:=
  D4FluxActualFormCartanPurePullback.plane_exterior_null a t i

theorem plane_exterior_word (a:Fin 4) (t:ℝ) (l:List Axis):
    planeExteriorTurn a t ((l.map covector).prod)=phase (planeWordWeight a l) t • (l.map covector).prod:=
  D4FluxActualFormCartanPurePullback.plane_exterior_word a t l

theorem plane_exterior_basis (a:Fin 4) (t:ℝ) (s:S):
    planeExteriorTurn a t (nullExbasis s)=phase (exteriorPlaneWeight a s) t • nullExbasis s:=
  D4FluxActualFormCartanPurePullback.plane_exterior_basis a t s

abbrev planeFormPullback:=D4FluxActualFormCartanPurePullback.planeFormPullback

theorem actual_form_plane_basis (a:Fin 4) (t:ℝ) (e:Axis→₀ℕ) (s:S):
    planeFormPullback a t (nullTensorBasis (e,s))=phase (formPlaneWeight a e s) t • nullTensorBasis (e,s):=
  D4FluxActualFormCartanPurePullback.actual_form_plane_basis a t e s

theorem actual_plane_form_evaluation (a:Fin 4) (t:ℝ) (x:Sphere) (T:Form):
    evaluate (complexify x.1) (planeFormPullback a t T)=
      planeExteriorTurn a t (evaluate (complexify (planePoint a t x).1) T):=
  D4FluxActualFormCartanPurePullback.actual_plane_form_evaluation a t x T

end D4FluxActualFormCartanPlanePullback
#print axioms AdS4CFT3.D4FluxActualFormCartanPlanePullback.actual_form_plane_basis
#print axioms AdS4CFT3.D4FluxActualFormCartanPlanePullback.actual_plane_form_evaluation
