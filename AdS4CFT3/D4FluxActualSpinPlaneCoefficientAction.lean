import AdS4CFT3.D4FluxActualFockPlaneSpinTurn
import AdS4CFT3.D4FluxActualScalarPlaneCoefficient
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary

/-! # Genuine independent Spin Cartan charge criterion

The actual Clifford half-angle rotation and actual orbital
single-plane rotation are combined on each Cartesian polynomial
spinor component. Equality with a fixed doubled integer character
at every real angle is equivalent to literal nonzero null
coefficients of that independent doubled weight. All four
coordinates of this character are therefore genuine Cartan
weights of the original angular fields, not abstract names.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinPlaneCoefficientAction
open D4FluxActualFockPlaneSpinTurn (halfPhase spinPlaneTurn true_spin_plane_turn)
open D4FluxActualSpinPlanePolynomialCharge (PlaneCharged TorusCharged totalPlane2 planeMonWeight)
open D4FluxActualFockPlaneWeights (spinPlaneWeight2)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem halfPhase_as_phase (q:ℤ) (t:ℝ):halfPhase q t=phase q (t/2):=rfl
theorem twice_halfPhase (q:ℤ) (t:ℝ):halfPhase (2*q) t=phase q t:=by
  unfold halfPhase phase
  congr 1
  push_cast
  ring

theorem halfPhase_add (q r:ℤ) (t:ℝ):halfPhase (q+r) t=halfPhase q t*halfPhase r t:=by
  simp only [halfPhase_as_phase,phase_add_charge]

theorem halfPhase_distinguishes (q r:ℤ) (H:∀t:ℝ,halfPhase q t=halfPhase r t):q=r:=by
  apply phase_distinguishes
  intro t
  simpa [halfPhase_as_phase,show 2*t/2=t by ring] using H (2*t)

def planeAction (a:Fin 4) (t:ℝ) (f:F):F:=
  fun c s=>halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (f c s)

theorem actual_individual_component (a:Fin 4) (t:ℝ) (c:Bool) (s:Ket) (f:F) (e:Axis→₀ℕ):
    (toNull (planeAction a t f) c s).coeff e=
      halfPhase (totalPlane2 a c s e) t*(toNull f c s).coeff e:=by
  change (polynomialInverse (halfPhase (spinPlaneWeight2 c s a) t • planePoly a t (f c s))).coeff e=_
  rw [map_smul,MvPolynomial.coeff_smul,smul_eq_mul]
  have Q:=true_plane_coeff a t (polynomialInverse (f c s)) e
  rw [poly_right] at Q
  rw [Q,totalPlane2,halfPhase_add,twice_halfPhase]
  change halfPhase (spinPlaneWeight2 c s a) t*(phase (planeMonWeight a e) t*(polynomialInverse (f c s)).coeff e)=_
  change _=(phase (planeMonWeight a e) t*halfPhase (spinPlaneWeight2 c s a) t)*(polynomialInverse (f c s)).coeff e
  ring

theorem exact_plane_character (a:Fin 4) (q:ℤ) (f:F):
    PlaneCharged a q (toNull f)↔∀t:ℝ,planeAction a t f=halfPhase q t • f:=by
  constructor
  · intro H t
    apply D4FluxActualSpinNullCharacter.cartEquiv.symm.injective
    change toNull (planeAction a t f)=toNull (halfPhase q t • f)
    rw [map_smul]
    funext c s
    ext e
    rw [actual_individual_component]
    change _=((halfPhase q t) • (toNull f c s)).coeff e
    rw [MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases E:(toNull f c s).coeff e=0
    · simp [E]
    · rw [H c s e E]
  · intro H c s e E
    apply halfPhase_distinguishes
    intro t
    have W:=congrArg (fun z:F=>(toNull z c s).coeff e) (H t)
    rw [actual_individual_component,map_smul] at W
    change _=((halfPhase q t) • (toNull f c s)).coeff e at W
    rw [MvPolynomial.coeff_smul,smul_eq_mul] at W
    exact mul_right_cancel₀ E W

theorem exact_torus_character (q:Fin 4→ℤ) (f:F):
    TorusCharged q (toNull f)↔∀a:Fin 4,∀t:ℝ,planeAction a t f=halfPhase (q a) t • f:=by
  constructor
  · intro H a;exact (exact_plane_character a (q a) f).mp (H a)
  · intro H a;exact (exact_plane_character a (q a) f).mpr (H a)

end D4FluxActualSpinPlaneCoefficientAction
#print axioms AdS4CFT3.D4FluxActualSpinPlaneCoefficientAction.exact_torus_character
