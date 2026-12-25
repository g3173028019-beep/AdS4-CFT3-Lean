import AdS4CFT3.D4FluxActualTensorCartanFiniteIsolation
import AdS4CFT3.D4FluxActualTensorCartanWeightBounds
import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions

/-! # Genuine exact-continuous isolation on homogeneous physical modules

At fixed homogeneous degree, the original scalar, vector and
tensor null coefficient weights are uniformly bounded. Hence
a sufficiently large joint cyclic level is not an aliasing
approximation: its actual fixed submodule equals the true
continuous four-character submodule. This includes the
original nested physical transverse/traceless tensor kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHarmonicIsolation
open D4FluxActualTensorCartanFiniteIsolation (continuousFixed joint_eq_continuous_of_uniform_bound)
open D4FluxActualTensorCartanWeightBounds
open D4FluxActualTensorCartanFieldCircles
open D4FluxActualTensorCartanPlaneAction (tensorWeight actual_plane_tensor_coeff)
open D4FluxActualTensorCartanVectorAction (vectorWeight actual_plane_vector_coeff)
open D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanReynolds (jointFixed)
open D4FluxActualTensorCartanDiagonalAction (Faithful)
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorRankMaps
open D4FluxActualNullCoframeTransform (polynomialInverse)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem q_le_absWeight (q:Fin 4→ℤ) (a:Fin 4):(q a).natAbs≤absWeight q:=
  Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)

theorem scalar_isolation (n k:ℕ) (q:Fin 4→ℤ) (B:n+absWeight q<k):
    jointFixed (scalarHarmFour n) k q=continuousFixed (scalarHarmFour n) q:=by
  let C:Exp→H n→ₗ[ℂ]ℂ:=fun e=>(scalarCoord e).comp (H n).subtype
  have I:Faithful C:=fun f g E=>Subtype.ext (scalar_faithful _ _ E)
  apply joint_eq_continuous_of_uniform_bound _ C planeMonWeight I
  · intro a t f e;exact scalar_diagonal a t f.val e
  · omega
  · intro f a e N
    have W:=scalar_harmonic_weight_bound n f a e N
    exact (Int.natAbs_sub_le _ _).trans_lt (by have Q:=q_le_absWeight q a;omega)

theorem vector_isolation (n k:ℕ) (q:Fin 4→ℤ) (B:n+1+absWeight q<k):
    jointFixed (vectorHarmFour n) k q=continuousFixed (vectorHarmFour n) q:=by
  let C:Axis×Exp→V n→ₗ[ℂ]ℂ:=fun i=>(vectorCoord i).comp (V n).subtype
  have I:Faithful C:=fun v w E=>Subtype.ext (vector_faithful _ _ E)
  apply joint_eq_continuous_of_uniform_bound _ C (fun a i=>vectorWeight a i.1 i.2) I
  · intro a t v i;exact actual_plane_vector_coeff a t v.val i.1 i.2
  · omega
  · intro v a i N
    have W:=vector_harmonic_weight_bound n v a i N
    exact (Int.natAbs_sub_le _ _).trans_lt (by have Q:=q_le_absWeight q a;omega)

theorem symmetric_isolation (n k:ℕ) (q:Fin 4→ℤ) (B:n+2+absWeight q<k):
    jointFixed (symHarmFour n) k q=continuousFixed (symHarmFour n) q:=by
  let C:(Axis×Axis)×Exp→SH n→ₗ[ℂ]ℂ:=fun i=>(tensorCoord i).comp (SH n).subtype
  have I:Faithful C:=fun T U E=>Subtype.ext (tensor_faithful _ _ E)
  apply joint_eq_continuous_of_uniform_bound _ C (fun a i=>tensorWeight a i.1 i.2) I
  · intro a t T i;exact actual_plane_tensor_coeff a t T.val i.1 i.2
  · omega
  · intro T a i N
    have W:=tensor_harmonic_weight_bound n T a i N
    exact (Int.natAbs_sub_le _ _).trans_lt (by have Q:=q_le_absWeight q a;omega)

def ttToSH (n:ℕ):TTKer n→ₗ[ℂ]SH (n+2):=
  (STF (n+2)).subtype.comp ((SD n).subtype.comp (TTKer n).subtype)

theorem ttToSH_injective (n:ℕ):Function.Injective (ttToSH n):=
  (STF (n+2)).subtype_injective.comp ((SD n).subtype_injective.comp (TTKer n).subtype_injective)

theorem TT_isolation (n k:ℕ) (q:Fin 4→ℤ) (B:n+4+absWeight q<k):
    jointFixed (ttFour n) k q=continuousFixed (ttFour n) q:=by
  let C:(Axis×Axis)×Exp→TTKer n→ₗ[ℂ]ℂ:=fun i=>
    (tensorCoord i).comp ((SH (n+2)).subtype.comp (ttToSH n))
  have I:Faithful C:=fun T U E=>ttToSH_injective n (Subtype.ext (tensor_faithful _ _ E))
  apply joint_eq_continuous_of_uniform_bound _ C (fun a i=>tensorWeight a i.1 i.2) I
  · intro a t T i;exact actual_plane_tensor_coeff a t (ttToSH n T).val i.1 i.2
  · omega
  · intro T a i N
    have W:=tensor_harmonic_weight_bound (n+2) (ttToSH n T) a i N
    exact (Int.natAbs_sub_le _ _).trans_lt (by have Q:=q_le_absWeight q a;omega)

end D4FluxActualTensorCartanHarmonicIsolation
#print axioms AdS4CFT3.D4FluxActualTensorCartanHarmonicIsolation.TT_isolation
