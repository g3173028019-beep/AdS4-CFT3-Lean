import AdS4CFT3.D4FluxActualCartanScalarResidueWindow
import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions
import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry

/-! # The true scalar harmonic joint finite character in null coordinates

The genuine four-circle original scalar harmonic joint
finite sector is equivalent to the actual homogeneous
null Laplace kernel whose nonzero coefficients have the
prescribed residue in every plane. The exact deck phase
iff integer divisibility establishes this description
in each direction. The harmonic and degree conditions
are the original actual scalar equations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarJointNull
open D4FluxActualCartanScalarResidueWindow (residue)
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualNullScalarCartanLaplacian (traceNull true_scalar_harmonic_null)
open D4FluxActualTensorCartanPhysicalActions (scalarHarmFour)
open D4FluxActualTensorCartanReynolds (jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualNullCoframeTransform (polynomialInverse polynomialTransform poly_left poly_right polyEquiv)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualScalarPlaneCoefficient (true_plane_coeff)
open D4FluxActualSpinPlaneSphereCharacter (nullInverse_homogeneous)
open D4FluxActualNullFormGradedShell (transformed_hom)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def residueSupport (k:ℕ) (q:Fin 4→ℤ) (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0 → residue k q (orbitWeight e)

def residueSpace (k:ℕ) (q:Fin 4→ℤ):Submodule ℂ P where
  carrier:={f|residueSupport k q f}
  zero_mem':=by intro e H;simp at H
  add_mem':=by
    intro u v U V e N
    rw [MvPolynomial.coeff_add] at N
    by_cases E:u.coeff e=0
    · rw [E,zero_add] at N;exact V e N
    · exact U e E
  smul_mem':=by
    intro a f H e N
    apply H e
    intro Z
    rw [MvPolynomial.coeff_smul,Z,smul_zero] at N
    exact N rfl

def nullJoint (n k:ℕ) (q:Fin 4→ℤ):Submodule ℂ P:=
  homogeneousSubmodule Axis ℂ n⊓(residueSpace k q⊓LinearMap.ker traceNull)

theorem exact_joint_null_support (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ) (f:H n):
    f∈jointFixed (scalarHarmFour n) k q↔residueSupport k q (polynomialInverse f.val):=by
  constructor
  · intro E e N a
    have K:=congrArg (fun v:H n=>(polynomialInverse v.val).coeff e)
      ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a))
    change (polynomialInverse (planePoly a (angle k) f.val)).coeff e=
      (polynomialInverse (phase (q a) (angle k) • f.val)).coeff e at K
    have G:=true_plane_coeff a (angle k) (polynomialInverse f.val) e
    rw [poly_right] at G
    rw [G,map_smul,MvPolynomial.coeff_smul,smul_eq_mul] at K
    exact (deck_phase_iff hk _ _).mp (mul_right_cancel₀ N K)
  · intro E
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply Subtype.ext
    apply polyEquiv.symm.injective
    change polynomialInverse (planePoly a (angle k) f.val)=
      polynomialInverse (phase (q a) (angle k) • f.val)
    ext e
    have G:=true_plane_coeff a (angle k) (polynomialInverse f.val) e
    rw [poly_right] at G
    rw [G,map_smul,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases N:(polynomialInverse f.val).coeff e=0
    · simp [N]
    · have P:phase (orbitWeight e a) (angle k)=phase (q a) (angle k):=
        (deck_phase_iff hk _ _).mpr (E e N a)
      rw [show D4FluxActualSpinPlanePolynomialCharge.planeMonWeight a e=orbitWeight e a from rfl,P]

theorem to_null_joint (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ)
    (f:jointFixed (scalarHarmFour n) k q):polynomialInverse f.val.val∈nullJoint n k q:=by
  have H:scalarHarmonic n f.val.val:=(H_mem _ _).mp f.val.2
  refine ⟨nullInverse_homogeneous ((homogeneous_iff _ _).mp H.1),
    (exact_joint_null_support n hk q f.val).mp f.2,?_⟩
  apply (true_scalar_harmonic_null _).mp
  rw [poly_right,H.2]

theorem to_scalar_harmonic (n k:ℕ) (q:Fin 4→ℤ) (f:nullJoint n k q):
    polynomialTransform f.val∈H n:=by
  apply (H_mem _ _).mpr
  exact ⟨(homogeneous_iff _ _).mpr (transformed_hom f.2.1),(true_scalar_harmonic_null _).mpr f.2.2.2⟩

def scalarJointNullEquiv (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    jointFixed (scalarHarmFour n) k q≃ₗ[ℂ]nullJoint n k q where
  toFun f:=⟨polynomialInverse f.val.val,to_null_joint n hk q f⟩
  invFun f:=⟨⟨polynomialTransform f.val,to_scalar_harmonic n k q f⟩,
    (exact_joint_null_support n hk q _).mpr (by change residueSupport k q (polynomialInverse (polynomialTransform f.val));rw [poly_left];exact f.2.2.1)⟩
  left_inv f:=Subtype.ext (Subtype.ext (poly_right f.val.val))
  right_inv f:=Subtype.ext (poly_left f.val)
  map_add' _ _:=Subtype.ext (map_add _ _ _)
  map_smul' _ _:=Subtype.ext (map_smul _ _ _)

end D4FluxActualCartanScalarJointNull
#print axioms AdS4CFT3.D4FluxActualCartanScalarJointNull.scalarJointNullEquiv
