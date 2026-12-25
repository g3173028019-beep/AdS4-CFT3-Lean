import AdS4CFT3.D4FluxActualSpinPlaneHaarSelection

/-! # Exact individual Cartan characters on the true real sphere

Homogeneous polynomial restriction to the sphere is faithful.
The actual orbital plane action preserves homogeneity because
its coordinate substitution is linear; the actual Clifford
half-phase acts only on the Fock coefficients. Thus the
pointwise geometric Spin eigencondition on homogeneous Weyl
fields is equivalent to the exact coefficient criterion, for
all real angles independently. This includes the true ordinary
spherical modes and both degree-shifted normal-slash branches.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinPlaneSphereCharacter
open D4FluxActualSpinPlaneHaarSelection (planeFieldTurn actual_field_turn_eval eval_scaled)
open D4FluxActualSpinPlaneCoefficientAction (planeAction exact_plane_character)
open D4FluxActualFockPlaneSpinTurn (halfPhase spinPlaneTurn true_spin_plane_turn)
open D4FluxActualFockPlaneWeights (spinPlaneWeight2)
open D4FluxActualSpinPlanePolynomialCharge (PlaneCharged TorusCharged)
open D4FluxActualScalarPlaneRotation (planePoly planePoint)
open D4FluxActualNullCoframeTransform (nullX invX nullify unnullify polynomialInverse)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxActualTensorVectorHarmonic (H_mem)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere eval_injective)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRealSphereRotationalGreen (pull)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem nullX_homogeneous (i:Axis):(nullX i).IsHomogeneous 1:=by
  unfold nullX nullify
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)

theorem invX_homogeneous (i:Axis):(invX i).IsHomogeneous 1:=by
  unfold invX unnullify
  split
  · rw [smul_eq_C_mul]
    exact ((isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)).C_mul _
  · rw [smul_eq_C_mul]
    exact ((isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)).C_mul _

theorem nullInverse_homogeneous {p:ℕ} {f:P} (H:f.IsHomogeneous p):
    (polynomialInverse f).IsHomogeneous p:=by
  simpa [polynomialInverse] using H.aeval invX invX_homogeneous

theorem plane_homogeneous {p:ℕ} {f:P} (H:f.IsHomogeneous p) (a:Fin 4) (t:ℝ):
    (planePoly a t f).IsHomogeneous p:=by
  have U:=nullInverse_homogeneous H
  have V(i:Axis):(D4FluxActualFormCircleCharacter.phase (D4FluxActualFockPlaneWeights.slotPlaneWeight a i) t • nullX i).IsHomogeneous 1:=by
    rw [smul_eq_C_mul]
    exact (nullX_homogeneous i).C_mul _
  simpa [planePoly] using U.aeval _ V

theorem action_homogeneous {p:ℕ} {f:F} {b:Bool} {s:Ket}
    (H:(f b s).IsHomogeneous p) (a:Fin 4) (t:ℝ):
    (planeAction a t f b s).IsHomogeneous p:=by
  unfold planeAction
  rw [smul_eq_C_mul]
  exact (plane_homogeneous H a t).C_mul _

theorem exact_homogeneous_plane_character {b:Bool} {p:ℕ} {f:F} (H:f∈HS b p) (a:Fin 4) (q:ℤ):
    PlaneCharged a q (toNull f)↔∀t:ℝ,planeFieldTurn b a t (evaluated b f)=halfPhase q t • evaluated b f:=by
  constructor
  · intro A t
    rw [←actual_field_turn_eval,(exact_plane_character a q f).mp A t,eval_scaled]
  · intro A
    apply (exact_plane_character a q f).mpr
    intro t
    funext c s
    by_cases C:c=b
    · subst c
      have P:=(HS_mem b p f).mp H
      have U:=(H_mem p _).mp (scalar_component p f P.1 b s)
      have HH:= (homogeneous_iff _ _).mp U.1
      have V:((halfPhase q t) • (f b s)).IsHomogeneous p:=by
        rw [smul_eq_C_mul]
        exact HH.C_mul _
      apply eval_injective (action_homogeneous HH a t) V
      intro x
      have B:=congrArg (fun w:D4FluxActualRealScalarSpinGradientNorm.Field=>w s x) (A t)
      rw [←actual_field_turn_eval,←eval_scaled] at B
      simpa only [evaluated,D4FluxRealSpherePolynomialDensity.eval_apply,Pi.smul_apply] using B
    · have Z:=(HS_mem b p f).mp H |>.2 c C s
      change halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (f c s)=_
      rw [Z,map_zero,smul_zero]
      change 0=halfPhase q t • f c s
      rw [Z,smul_zero]

theorem exact_real_sphere_torus {b:Bool} {p:ℕ} {f:F} (H:f∈HS b p) (q:Fin 4→ℤ):
    TorusCharged q (toNull f)↔∀a:Fin 4,∀t:ℝ,planeFieldTurn b a t (evaluated b f)=halfPhase (q a) t • evaluated b f:=by
  constructor
  · intro A a;exact (exact_homogeneous_plane_character H a (q a)).mp (A a)
  · intro A a;exact (exact_homogeneous_plane_character H a (q a)).mpr (A a)

end D4FluxActualSpinPlaneSphereCharacter
#print axioms AdS4CFT3.D4FluxActualSpinPlaneSphereCharacter.exact_real_sphere_torus
