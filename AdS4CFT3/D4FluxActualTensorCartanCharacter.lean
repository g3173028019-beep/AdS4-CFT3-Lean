import AdS4CFT3.D4FluxActualTensorCartanPlaneAction
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import AdS4CFT3.D4FluxActualTensorNullScalarWeights

/-! # Exact independent geometric tensor Cartan character

The simultaneous eigencharacter condition of the genuine
base-and-two-slot real plane action is equivalent to the
support condition of its real invertible polynomial tensor
coordinates. In particular different continuous weights
are not identified merely by congruence modulo the lens level.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanCharacter
open D4FluxActualTensorCartanPlaneAction
  (tensorPlaneTurn coeffNull tensorWeight actual_plane_tensor_coeff)
open D4FluxActualTensorNullCoordinates (read write write_read)
open D4FluxActualTensorChargeIsolation (read_smul)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_right)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def tensorCartanSupport (q:Fin 4→ℤ) (T:Field):Prop:=
  ∀ij:Axis×Axis,∀e:Axis→₀ℕ,coeffNull T ij e≠0→∀a:Fin 4,tensorWeight a ij e=q a

def geometricTensorCartan (q:Fin 4→ℤ) (T:Field):Prop:=
  ∀a:Fin 4,∀t:ℝ,tensorPlaneTurn a t T=phase (q a) t • T

theorem coeffNull_smul (c:ℂ) (T:Field) (ij:Axis×Axis) (e:Axis→₀ℕ):
    coeffNull (c • T) ij e=c*coeffNull T ij e:=by
  simp only [coeffNull,read_smul,Pi.smul_apply,map_smul,MvPolynomial.coeff_smul,smul_eq_mul]

theorem actual_tensor_coeff_injective {T U:Field}
    (E:∀ij:Axis×Axis,∀e:Axis→₀ℕ,coeffNull T ij e=coeffNull U ij e):T=U:=by
  have H:read T=read U:=by
    funext ij
    have R:polynomialInverse (read T ij)=polynomialInverse (read U ij):=by
      ext e
      exact E ij e
    exact (by simpa only [poly_right] using congrArg polynomialTransform R)
  simpa only [write_read] using congrArg write H

theorem true_tensor_Cartan_character (q:Fin 4→ℤ) (T:Field):
    geometricTensorCartan q T↔tensorCartanSupport q T:=by
  constructor
  · intro H ij e N a
    apply phase_distinguishes
    intro t
    have E:=congrArg (fun U:Field=>coeffNull U ij e) (H a t)
    rw [actual_plane_tensor_coeff,coeffNull_smul] at E
    exact mul_right_cancel₀ N E
  · intro H a t
    apply actual_tensor_coeff_injective
    intro ij e
    rw [actual_plane_tensor_coeff,coeffNull_smul]
    by_cases E:coeffNull T ij e=0
    · simp [E]
    · rw [H ij e E a]

theorem distinct_tensor_characters_zero {q r:Fin 4→ℤ} {T:Field}
    (Q:geometricTensorCartan q T) (R:geometricTensorCartan r T) (N:q≠r):T=0:=by
  apply actual_tensor_coeff_injective
  intro ij e
  have E:coeffNull T ij e=0:=by
    by_contra H
    exact N (funext (fun a=>((true_tensor_Cartan_character _ _).mp Q ij e H a).symm.trans
      ((true_tensor_Cartan_character _ _).mp R ij e H a)))
  rw [E,←zero_smul ℂ (0:Field),coeffNull_smul,zero_mul]

end D4FluxActualTensorCartanCharacter
#print axioms AdS4CFT3.D4FluxActualTensorCartanCharacter.true_tensor_Cartan_character
