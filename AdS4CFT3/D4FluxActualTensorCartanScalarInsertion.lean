import AdS4CFT3.D4FluxActualTensorCartanHaarUnitary
import AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank
import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry

/-! # Actual continuous four-charge selection for tensor-scalar angular insertion

Multiplying an actual polynomial tensor field by an actual
scalar polynomial transforms with the sum of their real
continuous plane characters. This follows directly from the
original tensor geometric pullback and polynomial
multiplication, not from representation labels. Take its
original true tensor Haar overlap with a genuine tensor
output. The actual single-plane unitary and phase
distinguishing force zero unless all four continuous charges
add exactly, even for lens-descending fields with congruent
but unequal weights. This is the geometric scalar insertion,
not a full nonlinear 11D vertex or interacting CFT OPE.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanScalarInsertion
open D4FluxActualTensorCartanHaarUnitary (actual_tensor_plane_unitary)
open D4FluxActualTensorCartanHaarAction (actual_Haar_plane_intertwines)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge)
open D4FluxActualScalarCubicHopfSelection (phase_star)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxAmbientFormOscillator (Axis)
open scoped InnerProductSpace
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def inserted (f:P) (T:Field):Field:=fun ij=>f*T ij

theorem actual_scalar_tensor_plane (a:Fin 4) (t:ℝ) (f:P) (T:Field):
    tensorPlaneTurn a t (inserted f T)=inserted (planePoly a t f) (tensorPlaneTurn a t T):=by
  funext ij
  simp only [tensorPlaneTurn,inserted,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

theorem actual_inserted_character {q r:Fin 4→ℤ} {f:P} {T:Field}
    (F:ScalarCartanCharacter q f) (E:geometricTensorCartan r T):
    geometricTensorCartan (fun a=>q a+r a) (inserted f T):=by
  intro a t
  rw [actual_scalar_tensor_plane,F a t,E a t]
  funext ij
  simp only [inserted,Pi.smul_apply,smul_eq_C_mul,phase_add_charge,map_mul]
  ring

theorem actual_tensor_character_orthogonal {q r:Fin 4→ℤ} {T U:Field}
    (E:geometricTensorCartan q T) (F:geometricTensorCartan r U) (N:q≠r):
    inner ℂ (tensorRep T) (tensorRep U)=0:=by
  classical
  have A:∃a:Fin 4,q a≠r a:=by
    by_contra H
    push_neg at H
    exact N (funext H)
  obtain ⟨a,H⟩:=A
  by_contra Z
  have W:∀t:ℝ,phase (-q a+r a) t=phase 0 t:=by
    intro t
    have D:=actual_tensor_plane_unitary a t (tensorRep T) (tensorRep U)
    rw [actual_Haar_plane_intertwines,actual_Haar_plane_intertwines,E a t,F a t,map_smul,map_smul,
      inner_smul_left,inner_smul_right,←mul_assoc,phase_star,←phase_add_charge] at D
    apply mul_right_cancel₀ Z
    simpa only [phase_zero_charge,one_mul] using D
  have L:=phase_distinguishes _ _ W
  omega

def geometricInsertion (U:Field) (f:P) (T:Field):ℂ:=
  inner ℂ (tensorRep U) (tensorRep (inserted f T))

theorem actual_tensor_scalar_four_weight_selection {qo qf qi:Fin 4→ℤ} {U T:Field} {f:P}
    (O:geometricTensorCartan qo U) (F:ScalarCartanCharacter qf f) (I:geometricTensorCartan qi T)
    (N:qo≠fun a=>qf a+qi a):geometricInsertion U f T=0:=
  actual_tensor_character_orthogonal O (actual_inserted_character F I) N

theorem actual_tensor_scalar_nonzero_selection {qo qf qi:Fin 4→ℤ} {U T:Field} {f:P}
    (O:geometricTensorCartan qo U) (F:ScalarCartanCharacter qf f) (I:geometricTensorCartan qi T)
    (N:geometricInsertion U f T≠0):∀a:Fin 4,qo a=qf a+qi a:=by
  have E:qo=(fun a=>qf a+qi a):=by
    by_contra Z
    exact N (actual_tensor_scalar_four_weight_selection O F I Z)
  exact congrFun E

end D4FluxActualTensorCartanScalarInsertion
#print axioms AdS4CFT3.D4FluxActualTensorCartanScalarInsertion.actual_tensor_scalar_nonzero_selection
