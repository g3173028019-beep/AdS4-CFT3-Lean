import AdS4CFT3.D4FluxActualOneFormCartesianCoordinates
import AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction
import AdS4CFT3.D4FluxActualTensorCartanVectorAction

/-! # Actual original grade-one Haar real plane pullback

Grade-one exterior basis indices are precisely the real
Cartesian singletons. The original Hilbert field coefficients
therefore transform by the same genuine real covector matrix
as the original vector polynomial, together with the true
measure-preserving scalar base pullback. The actual one-form
restriction intertwines exactly, without any pending
all-grade exterior Cartan matrix or rank construction.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormHaarPlaneAction
open D4FluxActualOneFormCartesianCoordinates (readOne actual_readOne_write)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualHaarIndividualPlaneScalarAction (scalarTurn scalarTurn_poly)
open D4FluxActualTensorCartanPlaneAction (planeEntry)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualHaarFormCircleAction (coordsCLM)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates restrict restrict_coordinate)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def singletonGrade (i:Axis):Grade 1:=⟨{i},by simp⟩

def gradeAxis (s:Grade 1):Axis:=Classical.choose (Finset.card_eq_one.mp s.2)

theorem singleton_gradeAxis (s:Grade 1):singletonGrade (gradeAxis s)=s:=
  Subtype.ext (Classical.choose_spec (Finset.card_eq_one.mp s.2)).symm

theorem gradeAxis_singleton (i:Axis):gradeAxis (singletonGrade i)=i:=by
  have H:=congrArg Subtype.val (singleton_gradeAxis (singletonGrade i))
  exact Finset.singleton_inj.mp H

def singletonEquiv:Axis≃Grade 1 where
  toFun:=singletonGrade
  invFun:=gradeAxis
  left_inv:=gradeAxis_singleton
  right_inv:=singleton_gradeAxis

theorem vectorForm_restrict_coordinate (v:VecField) (i:Axis):
    coordinates 1 (restrict 1 (vectorForm v)) (singletonGrade i)=embed (evalPoly (v i)):=by
  rw [restrict_coordinate]
  exact congrArg (fun f=>embed (evalPoly f)) (congrFun (actual_readOne_write v) i)

def row (a:Fin 4) (t:ℝ) (s:Grade 1):H 1→L[ℂ]HilbScalar:=
  ∑i:Axis,planeEntry a t (gradeAxis s) i • ((scalarTurn a t).comp
    ((ContinuousLinearMap.proj (singletonGrade i)).comp (coordsCLM 1).toContinuousLinearMap))

def oneHaarTurn (a:Fin 4) (t:ℝ):H 1→L[ℂ]H 1:=
  (coordsCLM 1).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (row a t))

theorem oneHaar_coordinate (a:Fin 4) (t:ℝ) (v:H 1) (s:Grade 1):
    coordinates 1 (oneHaarTurn a t v) s=
      ∑i:Axis,planeEntry a t (gradeAxis s) i • scalarTurn a t (coordinates 1 v (singletonGrade i)):=by
  change (coordsCLM 1) ((coordsCLM 1).symm (fun s=>row a t s v)) s=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [row,coordsCLM,coordinates]

theorem actual_oneHaar_turn_vector (a:Fin 4) (t:ℝ) (v:VecField):
    oneHaarTurn a t (restrict 1 (vectorForm v))=restrict 1 (vectorForm (vectorPlaneTurn a t v)):=by
  apply (coordinates 1).injective
  funext s
  rw [←singleton_gradeAxis s,oneHaar_coordinate,gradeAxis_singleton]
  simp only [vectorForm_restrict_coordinate,scalarTurn_poly,vectorPlaneTurn,map_sum,←MvPolynomial.smul_eq_C_mul,map_smul]

end D4FluxActualOneFormHaarPlaneAction
#print axioms AdS4CFT3.D4FluxActualOneFormHaarPlaneAction.actual_oneHaar_turn_vector
