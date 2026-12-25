import AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Actual bosonic tensor and exterior-form scalar insertion matrices

The genuine internal metric tensor and C3/coexact-form harmonic
Hilbert spaces use the already proved physical Cartesian tensor
and exterior coefficient evaluation maps. Multiplying their actual
components by a scalar polynomial therefore has exactly the
finite real-sphere moment formula on those spaces, with their
existing physical pairing (not an arbitrary component metric).
The exterior reconstruction stays in the same true exterior
grade. These componentwise scalar insertions cover the geometric
parts of mixed KK overlaps; they do not assume closure under
transversality or give the full nonlinear eleven-dimensional vertex. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonicAngularPolynomialVertices
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualTensorHaarHarmonicLayers (Idx HT coords tensorRep tensor_coordinate)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate build build_coeff build_grade)
open D4FluxActualHaarPolynomialIntegration (conjugatePoly exactMoment actual_pair_as_polynomial integrate_polynomial)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSphereAngularMeasure (embed)
open scoped InnerProductSpace
def tensorInsertion (p:P) (T:Field):Field:=fun i=>p*T i
theorem tensor_moment_vertex (p:P) (T U:Field):
    inner ℂ (tensorRep U) (tensorRep (tensorInsertion p T))=
      ∑i:Idx,let v:=conjugatePoly (U i)*p*T i
             ∑e∈v.support,v.coeff e*exactMoment e:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl;intro i _
  change inner ℂ (coords (tensorRep U) i) (coords (tensorRep (tensorInsertion p T)) i)=_
  rw [tensor_coordinate,tensor_coordinate,scalar_pair]
  rw [tensorInsertion,actual_pair_as_polynomial,←mul_assoc,integrate_polynomial]
def formInsertion (r:ℕ) (p:P) (T:Form):Form:=
  build r (fun s=>p*coeff s.val T)
theorem formInsertion_grade (r:ℕ) (p:P) (T:Form):
    D4FluxAmbientFormOscillator.degree actual (formInsertion r p T)=(r:ℂ) • formInsertion r p T:=
  build_grade _ _
theorem formInsertion_coeff (r:ℕ) (p:P) (T:Form) (s:Grade r):
    coeff s.val (formInsertion r p T)=p*coeff s.val T:=build_coeff _ _ _
theorem exterior_moment_vertex (r:ℕ) (p:P) (T U:Form):
    inner ℂ (restrict r U) (restrict r (formInsertion r p T))=
      ∑s:Grade r,let v:=conjugatePoly (coeff s.val U)*p*coeff s.val T
                ∑e∈v.support,v.coeff e*exactMoment e:=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl;intro s _
  change inner ℂ (coordinates r (restrict r U) s)
    (coordinates r (restrict r (formInsertion r p T)) s)=_
  rw [restrict_coordinate,restrict_coordinate,formInsertion_coeff]
  change pair (evalPoly (coeff s.val U)) (evalPoly (p*coeff s.val T))=_
  rw [actual_pair_as_polynomial,←mul_assoc,integrate_polynomial]
end AdS4CFT3.D4FluxActualBosonicAngularPolynomialVertices
#print axioms AdS4CFT3.D4FluxActualBosonicAngularPolynomialVertices.tensor_moment_vertex
#print axioms AdS4CFT3.D4FluxActualBosonicAngularPolynomialVertices.exterior_moment_vertex
