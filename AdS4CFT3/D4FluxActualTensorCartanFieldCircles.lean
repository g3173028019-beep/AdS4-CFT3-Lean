import AdS4CFT3.D4FluxActualTensorCartanDiagonalAction
import AdS4CFT3.D4FluxActualTensorCartanCharacter
import AdS4CFT3.D4FluxActualTensorCartanVectorAction

/-! # True four commuting geometric circles on polynomial fields

The actual polynomial scalar, genuine one-slot vector, and
genuine two-slot tensor plane actions now receive their
joint geometric circle laws from original faithful coordinate
maps, not from a representation assigned to weight labels.
Every action is definitionally the real rotation already
intertwined with the physical rank maps.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanFieldCircles
open D4FluxActualTensorCartanReynolds (FourCircle Equivariant)
open D4FluxActualTensorCartanDiagonalAction (Faithful fourOfDiagonal)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurnLin tensorWeight coeffNull actual_plane_tensor_coeff)
open D4FluxActualTensorCartanCharacter (actual_tensor_coeff_injective)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurnLin vectorWeight vectorCoeff actual_plane_vector_coeff)
open D4FluxActualTensorNullCoordinates (read read_formula write write_read vCoordinates VRead VWrite VWrite_read)
open D4FluxActualNullCoframeTransform (polynomialInverse polynomialTransform poly_right)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field VecField)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev Exp:=Axis→₀ℕ
def scalarCoord (e:Exp):P→ₗ[ℂ]ℂ:=(lcoeff ℂ e).comp polynomialInverse.toLinearMap

theorem scalarCoord_apply (e:Exp) (f:P):scalarCoord e f=(polynomialInverse f).coeff e:=rfl

theorem scalar_faithful:Faithful scalarCoord:=by
  intro f g E
  have K:polynomialInverse f=polynomialInverse g:=by ext e;exact E e
  simpa only [poly_right] using congrArg polynomialTransform K

theorem scalar_diagonal (a:Fin 4) (t:ℝ) (f:P) (e:Exp):
    scalarCoord e (planePoly a t f)=D4FluxActualFormCircleCharacter.phase (planeMonWeight a e) t*scalarCoord e f:=by
  rw [scalarCoord_apply,scalarCoord_apply]
  have E:=true_plane_coeff a t (polynomialInverse f) e
  rwa [poly_right] at E

def scalarFour:FourCircle P:=
  fourOfDiagonal (fun a t=>(planePoly a t).toLinearMap) scalarCoord planeMonWeight scalar_faithful scalar_diagonal

def vectorCoord (i:Axis×Exp):VecField→ₗ[ℂ]ℂ:=
  (scalarCoord i.2).comp ((LinearMap.proj i.1).comp vCoordinates.toLinearMap)

theorem vectorCoord_apply (i:Axis×Exp) (v:VecField):vectorCoord i v=vectorCoeff v i.1 i.2:=rfl

theorem vector_faithful:Faithful vectorCoord:=by
  intro v w E
  have K:VRead v=VRead w:=by
    funext i
    apply scalar_faithful
    intro e
    exact E (i,e)
  simpa only [VWrite_read] using congrArg VWrite K

def vectorFour:FourCircle VecField:=
  fourOfDiagonal vectorPlaneTurnLin vectorCoord (fun a i=>vectorWeight a i.1 i.2) vector_faithful
    (fun a t v i=>actual_plane_vector_coeff a t v i.1 i.2)

def tensorRead:Field→ₗ[ℂ]Field where
  toFun:=read
  map_add' T U:=by
    funext ij
    rcases ij with ⟨i,j⟩
    simp only [read_formula,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r T:=by
    funext ij
    rcases ij with ⟨i,j⟩
    simp only [read_formula,Pi.smul_apply,mul_smul_comm,←Finset.smul_sum,RingHom.id_apply]

def tensorCoord (i:(Axis×Axis)×Exp):Field→ₗ[ℂ]ℂ:=
  (scalarCoord i.2).comp ((LinearMap.proj i.1).comp tensorRead)

theorem tensorCoord_apply (i:(Axis×Axis)×Exp) (T:Field):tensorCoord i T=coeffNull T i.1 i.2:=rfl

theorem tensor_faithful:Faithful tensorCoord:=by
  intro T U E
  apply actual_tensor_coeff_injective
  intro ij e
  exact E (ij,e)

def tensorFour:FourCircle Field:=
  fourOfDiagonal tensorPlaneTurnLin tensorCoord (fun a i=>tensorWeight a i.1 i.2) tensor_faithful
    (fun a t T i=>actual_plane_tensor_coeff a t T i.1 i.2)

end D4FluxActualTensorCartanFieldCircles
#print axioms AdS4CFT3.D4FluxActualTensorCartanFieldCircles.scalarFour
#print axioms AdS4CFT3.D4FluxActualTensorCartanFieldCircles.vectorFour
#print axioms AdS4CFT3.D4FluxActualTensorCartanFieldCircles.tensorFour
