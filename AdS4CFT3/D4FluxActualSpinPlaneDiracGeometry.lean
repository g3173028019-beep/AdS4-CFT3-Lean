import AdS4CFT3.D4FluxActualSpinPlaneCoefficientAction
import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance

/-! # Actual Cartesian Dirac operators preserve each continuous Spin Cartan weight

The genuine Cartesian-to-null polynomial intertwiner relates
the original Clifford/Dirac/normal-slash operators to the
exact coefficient operators. The four genuine independent
continuous rotation eigenconditions, not just their Hopf sum,
are invariant under both first-order Clifford operations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry
open D4FluxActualSpinPlaneCoefficientAction (planeAction exact_plane_character exact_torus_character)
open D4FluxActualSpinPlanePolynomialCharge (PlaneCharged TorusCharged actual_plane_D actual_plane_slash)
open D4FluxActualFockPlaneSpinTurn (halfPhase)
open D4FluxActualSpinNullCharacter (toNull toCart null_cart cart_null)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxRaritaHopfPolynomialDirac (nullD D_intertwiner)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
set_option backward.isDefEq.respectTransparency false

theorem actual_D_null (f:F):toNull (D actual f)=nullD (toNull f):=by
  have H:=D_intertwiner (toNull f)
  rw [lift_agrees,lift_agrees,cart_null] at H
  rw [H,null_cart]

theorem actual_slash_null (f:F):toNull (slash actual f)=nullSlash (toNull f):=by
  have H:=slash_intertwiner (toNull f)
  rw [lift_agrees,lift_agrees,cart_null] at H
  rw [H,null_cart]

theorem true_cartesian_plane_D {a:Fin 4} {q:ℤ} {f:F}
    (H:∀t:ℝ,planeAction a t f=halfPhase q t • f):
    ∀t:ℝ,planeAction a t (D actual f)=halfPhase q t • D actual f:=by
  apply (exact_plane_character a q _).mp
  rw [actual_D_null]
  exact actual_plane_D ((exact_plane_character a q f).mpr H)

theorem true_cartesian_plane_slash {a:Fin 4} {q:ℤ} {f:F}
    (H:∀t:ℝ,planeAction a t f=halfPhase q t • f):
    ∀t:ℝ,planeAction a t (slash actual f)=halfPhase q t • slash actual f:=by
  apply (exact_plane_character a q _).mp
  rw [actual_slash_null]
  exact actual_plane_slash ((exact_plane_character a q f).mpr H)

theorem true_cartesian_torus_D {q:Fin 4→ℤ} {f:F}
    (H:∀a:Fin 4,∀t:ℝ,planeAction a t f=halfPhase (q a) t • f):
    ∀a:Fin 4,∀t:ℝ,planeAction a t (D actual f)=halfPhase (q a) t • D actual f:=fun a=>true_cartesian_plane_D (H a)

theorem true_cartesian_torus_slash {q:Fin 4→ℤ} {f:F}
    (H:∀a:Fin 4,∀t:ℝ,planeAction a t f=halfPhase (q a) t • f):
    ∀a:Fin 4,∀t:ℝ,planeAction a t (slash actual f)=halfPhase (q a) t • slash actual f:=fun a=>true_cartesian_plane_slash (H a)

end D4FluxActualSpinPlaneDiracGeometry
#print axioms AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry.true_cartesian_torus_D
#print axioms AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry.true_cartesian_torus_slash
