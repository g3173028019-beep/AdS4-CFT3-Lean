import AdS4CFT3.D4FluxActualTensorCartanSlotRank
import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry

/-! # Original tensor Cartan filtering in genuine null coordinates

Use the actual inverse two-slot tensor coframe and actual
scalar inverse null polynomial transform. In each genuine
slot, retain exactly the scalar four-weight shifted by the
two actual covector weights. Then invert the true coordinate
transforms. The filter preserves actual harmonicity and
symmetry, and every retained actual original tensor is
literally a continuous full-Cartan character. No generic
averaging argument is needed for this concrete projection.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanPolynomialProjection
open D4FluxActualTensorCartanSlotRank (tensorShift)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan true_tensor_Cartan_character actual_tensor_coeff_injective)
open D4FluxActualTensorCartanPlaneAction (coeffNull tensorWeight)
open D4FluxActualTensorNullCoordinates (read write read_write read_sym write_sym)
open D4FluxActualTensorChargedCoordinates (read_h write_h)
open D4FluxActualNullCoframeTransform (polynomialInverse polynomialTransform poly_left poly_right)
open D4FluxActualNullScalarCartanProjection (projectCartan project_weight project_coeff project_hom trace_project orbitWeight)
open D4FluxActualNullScalarCartanLaplacian (traceNull true_scalar_harmonic_null)
open D4FluxActualSpinPlaneSphereCharacter (nullInverse_homogeneous)
open D4FluxActualNullFormGradedShell (transformed_hom)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def scalarProject (q:Fin 4→ℤ):P→ₗ[ℂ]P:=
  polynomialTransform.toLinearMap.comp ((projectCartan q).comp polynomialInverse.toLinearMap)

theorem scalarProject_harmonic {n:ℕ} (q:Fin 4→ℤ) {f:P} (H:scalarHarmonic n f):
    scalarHarmonic n (scalarProject q f):=by
  have A:traceNull (polynomialInverse f)=0:=by
    apply (true_scalar_harmonic_null _).mp
    rw [poly_right,H.2]
  constructor
  · apply (homogeneous_iff _ _).mpr
    exact transformed_hom (project_hom (nullInverse_homogeneous ((homogeneous_iff _ _).mp H.1)) q)
  · change scalarLap (polynomialTransform (projectCartan q (polynomialInverse f)))=0
    apply (true_scalar_harmonic_null _).mpr
    rw [trace_project,A,map_zero]

def tensorProject (q:Fin 4→ℤ) (T:Field):Field:=
  write (fun ij=>scalarProject (tensorShift q ij) (read T ij))

theorem actual_tensorProject_read (q:Fin 4→ℤ) (T:Field):
    read (tensorProject q T)=fun ij=>scalarProject (tensorShift q ij) (read T ij):=by
  unfold tensorProject
  rw [read_write]

theorem actual_tensorProject_coeff (q:Fin 4→ℤ) (T:Field) (ij:Axis×Axis) (e:Axis→₀ℕ):
    coeffNull (tensorProject q T) ij e=
      if (fun a:Fin 4=>tensorWeight a ij e)=q then coeffNull T ij e else 0:=by
  rw [coeffNull,actual_tensorProject_read]
  change (polynomialInverse (polynomialTransform (projectCartan _ (polynomialInverse (read T ij))))).coeff e=_
  rw [poly_left,project_coeff]
  have E:orbitWeight e=tensorShift q ij↔(fun a:Fin 4=>tensorWeight a ij e)=q:=by
    constructor
    · intro H
      funext a
      have W:=congrFun H a
      unfold orbitWeight tensorShift at W
      unfold tensorWeight
      omega
    · intro H
      funext a
      have W:=congrFun H a
      unfold tensorWeight at W
      unfold orbitWeight tensorShift
      omega
  rw [E]
  rfl

theorem actual_tensorProject_character (q:Fin 4→ℤ) (T:Field):
    geometricTensorCartan q (tensorProject q T):=by
  apply (true_tensor_Cartan_character _ _).mpr
  intro ij e N a
  rw [actual_tensorProject_coeff] at N
  split_ifs at N with H
  · exact congrFun H a
  · exact (N rfl).elim

theorem tensorProject_harmonic {n:ℕ} (q:Fin 4→ℤ) {T:Field} (H:tensorHarmonic n T):
    tensorHarmonic n (tensorProject q T):=by
  apply write_h
  intro ij
  exact scalarProject_harmonic (tensorShift q ij) (read_h H ij)

theorem tensorProject_symmetric (q:Fin 4→ℤ) {T:Field} (H:symmetric T):
    symmetric (tensorProject q T):=by
  apply write_sym
  intro i j
  rw [read_sym H i j]
  have E:tensorShift q (i,j)=tensorShift q (j,i):=by
    funext a;unfold tensorShift;rw [add_comm (D4FluxActualFockPlaneWeights.slotPlaneWeight a i)]
  rw [E]

end D4FluxActualTensorCartanPolynomialProjection
#print axioms AdS4CFT3.D4FluxActualTensorCartanPolynomialProjection.actual_tensorProject_character
