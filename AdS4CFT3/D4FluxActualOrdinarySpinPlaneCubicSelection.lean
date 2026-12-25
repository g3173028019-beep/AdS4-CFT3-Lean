import AdS4CFT3.D4FluxActualSpinPlaneHaarSelection
import AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry
import AdS4CFT3.D4FluxActualOrdinarySpinorCubicSelection

/-! # Full individual Cartan-charge selection of signed ordinary angular insertions

The actual scalar angular insertion multiplies the original
polynomial spinor representatives. In a single real plane
its orbital integer charge shifts the doubled Spin weight by
twice that scalar charge, independently of all other planes.
The actual measured Haar overlap consequently vanishes if
even one plane violates charge conservation. Both signed
ordinary modes use the true normal-slash branch, whose
independent Cartan character has already been shown invariant.
This is an exact refined angular selection rule, not a
statement of the full interacting supergravity Yukawa vertex.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinarySpinPlaneCubicSelection
open D4FluxActualSpinPlaneHaarSelection (unequal_true_plane_orthogonal)
open D4FluxActualSpinPlaneCoefficientAction (planeAction exact_plane_character twice_halfPhase halfPhase_add)
open D4FluxActualSpinPlaneDiracGeometry (actual_slash_null)
open D4FluxActualSpinPlanePolynomialCharge (PlaneCharged TorusCharged actual_plane_slash)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualFockPlaneSpinTurn (halfPhase)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualFockPlaneWeights (spinPlaneWeight2)
open D4FluxActualOrdinarySpinorCubicSelection (angularOverlap insertScalar signedCoeff)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def ScalarPlaneCharged (a:Fin 4) (q:ℤ) (p:P):Prop:=
  ∀t:ℝ,planePoly a t p=phase q t • p
def multiplyScalar (p:P) (f:F):F:=fun c s=>p*f c s

theorem insert_actual_polynomial (b:Bool) (p:P) (f:F):
    evaluated b (multiplyScalar p f)=insertScalar p (evaluated b f):=by
  funext s
  exact map_mul evalPoly p (f b s)

theorem actual_scalar_shift {a:Fin 4} {q r:ℤ} {p:P} {f:F}
    (H:ScalarPlaneCharged a q p) (K:PlaneCharged a r (toNull f)):
    PlaneCharged a (2*q+r) (toNull (multiplyScalar p f)):=by
  apply (exact_plane_character a (2*q+r) _).mpr
  intro t
  funext c s
  have V:=congrArg (fun g:F=>g c s) ((exact_plane_character a r f).mp K t)
  change halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (f c s)=halfPhase r t • f c s at V
  change halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (p*f c s)=halfPhase (2*q+r) t • (p*f c s)
  rw [map_mul,H t,halfPhase_add,twice_halfPhase]
  calc
    _=phase q t • (p*(halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (f c s))):=by
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_comm]
    _=_:=by rw [V,mul_smul_comm,smul_smul]

theorem actual_individual_insertion_selection {b:Bool} {a:Fin 4} {q r z:ℤ}
    {p:P} {u v:F} (Hp:ScalarPlaneCharged a q p)
    (Hu:PlaneCharged a r (toNull u)) (Hv:PlaneCharged a z (toNull v))
    (N:2*q+r≠z):angularOverlap b p u v=0:=by
  unfold angularOverlap
  rw [←insert_actual_polynomial]
  exact unequal_true_plane_orthogonal Hv (actual_scalar_shift Hp Hu) N.symm

theorem actual_signed_plane_charge (b:Bool) (n:ℕ) (sgn:Bool) (a:Fin 4) (q:ℤ)
    (u:MS (if sgn then !b else b) n)
    (H:PlaneCharged a q (toNull u.val)):
    PlaneCharged a q (toNull (signedCoeff b n sgn u)):=by
  cases sgn
  · exact H
  · change PlaneCharged a q (toNull (slash actual u.val))
    rw [actual_slash_null]
    exact actual_plane_slash H

theorem true_signed_individual_selection
    {a:Fin 4} {q r z:ℤ} {n l:ℕ} (b:Bool) (sin sout:Bool) {p:P}
    (u:MS (if sin then !b else b) n) (v:MS (if sout then !b else b) l)
    (Hp:ScalarPlaneCharged a q p) (Hu:PlaneCharged a r (toNull u.val))
    (Hv:PlaneCharged a z (toNull v.val)) (N:2*q+r≠z):
    angularOverlap b p (signedCoeff b n sin u) (signedCoeff b l sout v)=0:=
  actual_individual_insertion_selection Hp (actual_signed_plane_charge b n sin a r u Hu)
    (actual_signed_plane_charge b l sout a z v Hv) N

theorem true_signed_torus_selection
    {q r z:Fin 4→ℤ} {n l:ℕ} (b:Bool) (sin sout:Bool) {p:P}
    (u:MS (if sin then !b else b) n) (v:MS (if sout then !b else b) l)
    (Hp:∀a:Fin 4,ScalarPlaneCharged a (q a) p)
    (Hu:TorusCharged r (toNull u.val)) (Hv:TorusCharged z (toNull v.val))
    (N:∃a:Fin 4,2*q a+r a≠z a):
    angularOverlap b p (signedCoeff b n sin u) (signedCoeff b l sout v)=0:=by
  rcases N with ⟨a,W⟩
  exact true_signed_individual_selection b sin sout u v (Hp a) (Hu a) (Hv a) W

end D4FluxActualOrdinarySpinPlaneCubicSelection
#print axioms AdS4CFT3.D4FluxActualOrdinarySpinPlaneCubicSelection.true_signed_torus_selection
