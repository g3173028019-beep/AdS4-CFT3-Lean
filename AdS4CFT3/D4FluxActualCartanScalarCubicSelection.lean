import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry
import AdS4CFT3.D4FluxActualScalarCubicAngularSelection
import AdS4CFT3.D4FluxActualHaarAmbientGradientEnergy
import AdS4CFT3.D4FluxActualScalarCubicHopfSelection

/-! # Actual scalar KK cubic Haar selection under the full four-plane torus

Each true single-plane real sphere rotation preserves the
actual assigned Haar measure. Scalar polynomial products
carry the added four orbital weights. Therefore the genuine
scalar three-field angular overlap vanishes unless each of
the four independent Cartan weights is conserved, even
among states with the same diagonal Hopf charge. Combine
this with the already proved true harmonic triangle and
parity rules. No bulk radial interaction or interacting
CFT OPE coefficient is inferred.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarCubicSelection
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter)
open D4FluxActualScalarPlaneRotation (planePoly plane_poly_pull)
open D4FluxActualScalarCubicHopfSelection (phase_star)
open D4FluxActualScalarCubicAngularSelection (exact_scalar_cubic_selection)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualHaarAmbientGradientEnergy (pairing_smul_left pairing_smul_right)
open D4FluxRealSphereRotationalGreen (pair rotation_pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (P)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem true_scalar_plane_pair (a:Fin 4) (t:ℝ) (f g:P):
    pair (evalPoly (planePoly a t f)) (evalPoly (planePoly a t g))=pair (evalPoly f) (evalPoly g):=by
  rw [plane_poly_pull,plane_poly_pull,rotation_pair]

theorem actual_scalar_plane_orthogonal {a:Fin 4} {q r:ℤ} {f g:P}
    (H:∀t:ℝ,planePoly a t f=phase q t • f)
    (K:∀t:ℝ,planePoly a t g=phase r t • g)
    (N:q≠r):pair (evalPoly f) (evalPoly g)=0:=by
  by_contra E
  apply N
  have W:∀t:ℝ,phase (-q+r) t=phase 0 t:=by
    intro t
    have V:=true_scalar_plane_pair a t f g
    rw [H t,K t,map_smul,map_smul,pairing_smul_left,pairing_smul_right,phase_star,←mul_assoc,←phase_add_charge] at V
    apply mul_right_cancel₀ E
    simpa only [phase_zero_charge,one_mul] using V
  have L:=phase_distinguishes _ _ W
  omega

def orbital_add (q r:Fin 4→ℤ):Fin 4→ℤ:=fun a=>q a+r a

theorem true_scalar_cartan_product {q r:Fin 4→ℤ} {f g:P}
    (H:ScalarCartanCharacter q f) (K:ScalarCartanCharacter r g):
    ScalarCartanCharacter (orbital_add q r) (f*g):=by
  intro a t
  change planePoly a t (f*g)=phase (q a+r a) t • (f*g)
  rw [map_mul,H a t,K a t,phase_add_charge,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem true_scalar_cartan_cubic_selection {q r z:Fin 4→ℤ} {f g h:P}
    (F:ScalarCartanCharacter q f) (G:ScalarCartanCharacter r g) (H:ScalarCartanCharacter z h)
    (N:∃a:Fin 4,q a+r a≠z a):inner ℂ (scalarRep h) (scalarRep (f*g))=0:=by
  obtain ⟨a,E⟩:=N
  rw [scalar_pair]
  exact actual_scalar_plane_orthogonal (H a) (true_scalar_cartan_product F G a) E.symm

theorem true_full_cartan_angular_selection {a b d:ℕ} {q r z:Fin 4→ℤ} {f g h:P}
    (hf:scalarHarmonic a f) (hg:scalarHarmonic b g) (hh:scalarHarmonic d h)
    (F:ScalarCartanCharacter q f) (G:ScalarCartanCharacter r g) (H:ScalarCartanCharacter z h)
    (N:a+b<d∨a+d<b∨b+d<a∨(a+b+d)%2≠0∨(∃j:Fin 4,q j+r j≠z j)):
    inner ℂ (scalarRep h) (scalarRep (f*g))=0:=by
  rcases N with T|T|T|T|T
  · exact exact_scalar_cubic_selection hf hg hh (Or.inl T)
  · exact exact_scalar_cubic_selection hf hg hh (Or.inr (Or.inl T))
  · exact exact_scalar_cubic_selection hf hg hh (Or.inr (Or.inr (Or.inl T)))
  · exact exact_scalar_cubic_selection hf hg hh (Or.inr (Or.inr (Or.inr T)))
  · exact true_scalar_cartan_cubic_selection F G H T

end D4FluxActualCartanScalarCubicSelection
#print axioms AdS4CFT3.D4FluxActualCartanScalarCubicSelection.true_full_cartan_angular_selection
