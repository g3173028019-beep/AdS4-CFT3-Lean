import AdS4CFT3.D4FluxActualTensorCartanProjectionReconstruct
import AdS4CFT3.D4FluxActualTensorCartanTargetProjection
import AdS4CFT3.D4FluxActualTensorCartanContractions

/-! # Original TT constraints of every actual Cartan projection

A true original TT polynomial tensor is the finite sum of
its actual homogeneous symmetric geometric Cartan pieces.
The real trace and normal maps intertwine every actual
plane. Each piece's trace and normal therefore have that
same exact integer character in the actual scalar and vector
targets. Apply the real target coefficient projection to
the original vanishing trace and normal sums: it isolates
the corresponding summand, proving both physical constraints
on that original projected tensor. No generic averaging
preimage or assumed representation dimension enters.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanTTProjectionKernel
open D4FluxActualTensorCartanPolynomialProjection
open D4FluxActualTensorCartanProjectionReconstruct (actual_tensor_full_projection_sum)
open D4FluxActualTensorCartanTargetProjection
open D4FluxActualTensorCartanContractions (actual_plane_tensor_trace actual_plane_tensor_normal)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan)
open D4FluxActualCartanScalarResidueWindow (weightBox)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualFormCircleCharacter (phase)
open MvPolynomial (X)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def fullTrace:Field→ₗ[ℂ]P where
  toFun:=traceField
  map_add' U V:=by simp only [traceField,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c T:=by simp only [traceField,Pi.smul_apply,←Finset.smul_sum,RingHom.id_apply]

def fullNormal:Field→ₗ[ℂ]VecField where
  toFun T:=fun j=>normal T j
  map_add' U V:=by funext j;simp only [normal,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c T:=by funext j;simp only [normal,Pi.smul_apply,mul_smul_comm,←Finset.smul_sum,RingHom.id_apply]

theorem trace_character {q:Fin 4→ℤ} {T:Field} (H:geometricTensorCartan q T):
    ScalarCartanCharacter q (traceField T):=by
  intro a t
  rw [←actual_plane_tensor_trace,H a t]
  exact map_smul fullTrace _ _

theorem normal_character {q:Fin 4→ℤ} {T:Field} (H:geometricTensorCartan q T):
    vectorCharacter q (fullNormal T):=by
  intro a t
  have E:fullNormal (tensorPlaneTurn a t T)=vectorPlaneTurn a t (fullNormal T):=
    funext (actual_plane_tensor_normal a t T)
  rw [←E,H a t,map_smul]

theorem projected_trace_zero {n:ℕ} {T:Field} (H:tensorTT n T) (q:Fin 4→ℤ) (Q:q∈weightBox (n+2)):
    traceField (tensorProject q T)=0:=by
  classical
  have E:=actual_tensor_full_projection_sum n (⟨T,H.1,H.2.1⟩:SH n)
  change (∑r∈weightBox (n+2),tensorProject r T)=T at E
  have G:=congrArg (fun U:Field=>scalarProject q (fullTrace U)) E
  rw [map_sum,map_sum] at G
  change (∑r∈weightBox (n+2),scalarProject q (traceField (tensorProject r T)))=
    scalarProject q (traceField T) at G
  rw [H.2.2.1,map_zero,Finset.sum_eq_single q] at G
  · rwa [scalarProject_same (trace_character (actual_tensorProject_character q T))] at G
  · intro r _ N
    exact scalarProject_other (trace_character (actual_tensorProject_character r T)) (Ne.symm N)
  · intro N
    exact (N Q).elim

theorem projected_normal_zero {n:ℕ} {T:Field} (H:tensorTT n T) (q:Fin 4→ℤ) (Q:q∈weightBox (n+2)):
    fullNormal (tensorProject q T)=0:=by
  classical
  have E:=actual_tensor_full_projection_sum n (⟨T,H.1,H.2.1⟩:SH n)
  change (∑r∈weightBox (n+2),tensorProject r T)=T at E
  have G:=congrArg (fun U:Field=>vectorProject q (fullNormal U)) E
  rw [map_sum,map_sum] at G
  have Z:fullNormal T=0:=funext H.2.2.2
  rw [Z,map_zero,Finset.sum_eq_single q] at G
  · rwa [vectorProject_same (normal_character (actual_tensorProject_character q T))] at G
  · intro r _ N
    exact vectorProject_other (normal_character (actual_tensorProject_character r T)) (Ne.symm N)
  · intro N
    exact (N Q).elim

theorem actual_projected_tensor_TT {n:ℕ} {T:Field} (H:tensorTT n T) (q:Fin 4→ℤ) (Q:q∈weightBox (n+2)):
    tensorTT n (tensorProject q T):=
  ⟨tensorProject_harmonic q H.1,tensorProject_symmetric q H.2.1,projected_trace_zero H q Q,
    fun j=>congrFun (projected_normal_zero H q Q) j⟩

end D4FluxActualTensorCartanTTProjectionKernel
#print axioms AdS4CFT3.D4FluxActualTensorCartanTTProjectionKernel.actual_projected_tensor_TT
