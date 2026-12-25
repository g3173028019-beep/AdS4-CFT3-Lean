import AdS4CFT3.D4FluxActualCartanScalarHarmonicRank
import AdS4CFT3.D4FluxActualScalarPlaneCoefficient
import AdS4CFT3.D4FluxActualSpinPlaneSphereCharacter

/-! # True scalar harmonic Cartan source and sphere action agree

The null trace kernel of the exact rank computation is
linearly equivalent to the actual real Cartesian harmonic
polynomial source. The genuine simultaneous four-plane
orbital eigencondition is precisely the original coefficient
orbit weight. Thus these dimensions are actual angular
harmonic ranks, with faithful true sphere/Haar restriction.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry
open D4FluxActualCartanScalarHarmonicRank (nullHarmonicCartan true_scalar_cartan_rank)
open D4FluxActualNullScalarCartanLaplacian (traceNull true_scalar_harmonic_null)
open D4FluxActualNullScalarCartanProjection (ScalarWeightSupport orbitWeight)
open D4FluxActualCartanScalarShellSpace (shellSpace)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualNullFormGradedShell (transformed_hom)
open D4FluxActualSpinPlaneSphereCharacter (nullInverse_homogeneous)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def ScalarCartanCharacter (q:Fin 4→ℤ) (f:P):Prop:=∀a:Fin 4,∀t:ℝ,planePoly a t f=phase (q a) t • f

theorem true_scalar_character (q:Fin 4→ℤ) (f:P):
    ScalarCartanCharacter q f↔ScalarWeightSupport q (polynomialInverse f):=by
  constructor
  · intro H e N
    funext a
    apply phase_distinguishes
    intro t
    have E:=congrArg (fun g:P=>(polynomialInverse g).coeff e) (H a t)
    have W:=true_plane_coeff a t (polynomialInverse f) e
    rw [poly_right] at W
    rw [W,map_smul,MvPolynomial.coeff_smul,smul_eq_mul] at E
    exact mul_right_cancel₀ N E
  · intro H a t
    apply D4FluxActualNullCoframeTransform.polyEquiv.symm.injective
    change polynomialInverse (planePoly a t f)=polynomialInverse (phase (q a) t • f)
    ext e
    have E:=true_plane_coeff a t (polynomialInverse f) e
    rw [poly_right] at E
    rw [E,map_smul,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases M:(polynomialInverse f).coeff e=0
    · simp [M]
    · rw [show planeMonWeight a e=q a from congrFun (H e M) a]

def scalarCharacterSpace (q:Fin 4→ℤ):Submodule ℂ P where
  carrier:={f|ScalarCartanCharacter q f}
  zero_mem':=by intro a t;simp
  add_mem':=by intro f g hf hg a t;rw [map_add,hf a t,hg a t,smul_add]
  smul_mem':=by intro r f hf a t;rw [map_smul,hf a t,smul_comm]

def scalarCartesianCartan (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ P:=H n⊓scalarCharacterSpace q

instance scalar_cartan_finite (n:ℕ) (q:Fin 4→ℤ):FiniteDimensional ℂ (scalarCartesianCartan n q):=
  Submodule.finiteDimensional_of_le (show scalarCartesianCartan n q≤H n from inf_le_left)

theorem scalar_to_null (n:ℕ) (q:Fin 4→ℤ) (f:scalarCartesianCartan n q):
    polynomialInverse f.val∈nullHarmonicCartan n q:=by
  have A:scalarHarmonic n f.val:=(H_mem n _).mp f.2.1
  have B:=(homogeneous_iff _ _).mp A.1
  have C:ScalarWeightSupport q (polynomialInverse f.val):=(true_scalar_character q f.val).mp f.2.2
  refine ⟨⟨nullInverse_homogeneous B,C⟩,?_⟩
  apply (true_scalar_harmonic_null _).mp
  rw [poly_right,A.2]

theorem null_to_scalar (n:ℕ) (q:Fin 4→ℤ) (f:nullHarmonicCartan n q):
    polynomialTransform f.val∈scalarCartesianCartan n q:=by
  refine ⟨(H_mem n _).mpr ⟨(homogeneous_iff _ _).mpr (transformed_hom f.2.1.1),
    (true_scalar_harmonic_null _).mpr f.2.2⟩,?_⟩
  apply (true_scalar_character q _).mpr
  rw [poly_left]
  exact f.2.1.2

def true_scalar_cartan_equiv (n:ℕ) (q:Fin 4→ℤ):
    scalarCartesianCartan n q≃ₗ[ℂ]nullHarmonicCartan n q where
  toFun f:=⟨polynomialInverse f.val,scalar_to_null n q f⟩
  invFun f:=⟨polynomialTransform f.val,null_to_scalar n q f⟩
  left_inv f:=Subtype.ext (poly_right f.val)
  right_inv f:=Subtype.ext (poly_left f.val)
  map_add' f g:=Subtype.ext (map_add _ _ _)
  map_smul' a f:=Subtype.ext (map_smul _ _ _)

theorem actual_scalar_cartan_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (scalarCartesianCartan n q)=if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0:=by
  rw [(true_scalar_cartan_equiv n q).finrank_eq,true_scalar_cartan_rank]

end D4FluxActualCartanScalarHarmonicGeometry
#print axioms AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry.actual_scalar_cartan_rank
