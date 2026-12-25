import AdS4CFT3.D4FluxActualScalarPlaneRotation
import AdS4CFT3.D4FluxActualHaarFormCircleAction
import AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers

/-! # Actual base scalar Haar rotation in one plane

The original real sphere rotation preserves the actual
round measure. Its literal pullback therefore gives a
bounded isometry on scalar Haar L² equivalence classes.
Lift coordinatewise to the genuine grade-zero Hilbert
module and identify the original polynomial scalar
restriction exactly. This is common to the actual tensor
and exterior-form geometric plane pullbacks.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction
open D4FluxActualScalarPlaneRotation (planePoint planePoly planePoly_eval)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxRealSphereRotationalGreen (rotate_preserving)
open D4FluxRealSphereAngularMeasure (HilbScalar angular embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualHaarFormCircleAction (coordsCLM)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualTensorPolynomialTT (scalarEmbed scalarEmbed_coeff)
open D4FluxActualAmbientExteriorForms (P)
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem planePreserving (a:Fin 4) (t:ℝ):MeasurePreserving (planePoint a t) angular angular:=
  rotate_preserving (evenAxis a) (oddAxis a) t

def scalarTurn (a:Fin 4) (t:ℝ):HilbScalar→L[ℂ]HilbScalar:=
  (Lp.compMeasurePreservingₗᵢ ℂ (planePoint a t) (planePreserving a t)).toContinuousLinearMap

def pullFunction (a:Fin 4) (t:ℝ) (f:C(Sphere,ℂ)):C(Sphere,ℂ):=
  f.comp (planePoint a t).toContinuousMap

theorem scalarTurn_embed (a:Fin 4) (t:ℝ) (f:C(Sphere,ℂ)):
    scalarTurn a t (embed f)=embed (pullFunction a t f):=by
  apply Lp.ext
  have h₁:=Lp.coeFn_compMeasurePreserving (embed f) (planePreserving a t)
  have h₂:=(planePreserving a t).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular f)
  exact h₁.trans (h₂.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular (pullFunction a t f)).symm)

theorem scalarTurn_poly (a:Fin 4) (t:ℝ) (f:P):
    scalarTurn a t (embed (evalPoly f))=embed (evalPoly (planePoly a t f)):=by
  rw [scalarTurn_embed]
  apply congrArg embed
  ext x
  exact (planePoly_eval a t x f).symm

def scalarGradeRow (a:Fin 4) (t:ℝ) (s:Grade 0):H 0→L[ℂ]HilbScalar:=
  (scalarTurn a t).comp ((ContinuousLinearMap.proj s).comp (coordsCLM 0).toContinuousLinearMap)

def scalarGradeTurn (a:Fin 4) (t:ℝ):H 0→L[ℂ]H 0:=
  (coordsCLM 0).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (scalarGradeRow a t))

theorem scalarGrade_coordinate (a:Fin 4) (t:ℝ) (v:H 0) (s:Grade 0):
    coordinates 0 (scalarGradeTurn a t v) s=scalarTurn a t (coordinates 0 v s):=by
  change (coordsCLM 0) ((coordsCLM 0).symm (fun s=>scalarGradeRow a t s v)) s=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem physical_scalarRep_turn (a:Fin 4) (t:ℝ) (f:P):
    scalarGradeTurn a t (scalarRep f)=scalarRep (planePoly a t f):=by
  apply (coordinates 0).injective
  funext s
  have E:s.val=∅:=Finset.card_eq_zero.mp s.2
  rw [scalarGrade_coordinate]
  change scalarTurn a t (coordinates 0 (restrict 0 (scalarEmbed f)) s)=
    coordinates 0 (restrict 0 (scalarEmbed (planePoly a t f))) s
  simp only [restrict_coordinate,E,scalarEmbed_coeff]
  exact scalarTurn_poly a t f

end D4FluxActualHaarIndividualPlaneScalarAction
#print axioms AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction.physical_scalarRep_turn
