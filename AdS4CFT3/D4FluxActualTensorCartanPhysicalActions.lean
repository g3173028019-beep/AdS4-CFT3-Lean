import AdS4CFT3.D4FluxActualTensorCartanFieldCircles
import AdS4CFT3.D4FluxActualTensorCartanInvariantSubspace
import AdS4CFT3.D4FluxActualTensorCartanDifferential
import AdS4CFT3.D4FluxActualTensorRankMaps
import AdS4CFT3.D4FluxActualTensorRankMapInstances

/-! # Genuine harmonic and physical TT rank-map four-circle actions

The actual scalar and vector harmonic spaces and symmetric
harmonic tensor space are invariant under the real independent
plane action. Restrict these literal maps to the true physical
trace, divergence, normal kernels. The original four
surjective rank maps are now genuinely equivariant for the
entire Cartan torus, rather than just the diagonal Hopf circle.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanFieldCircles (scalarFour vectorFour tensorFour)
open D4FluxActualTensorCartanInvariantSubspace (subFour)
open D4FluxActualTensorCartanReynolds (FourCircle Equivariant)
open D4FluxActualTensorCartanJointRank (kerFour)
open D4FluxActualTensorCartanContractions
open D4FluxActualTensorCartanDifferential
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def scalarHarmFour (n:ℕ):FourCircle (H n):=
  subFour scalarFour (H n) (fun a t f P=>
    (H_mem _ _).mpr (actual_plane_scalar_harmonic a t ((H_mem _ _).mp P)))

def vectorHarmFour (n:ℕ):FourCircle (V n):=
  subFour vectorFour (V n) (fun a t v P=>
    (V_mem _ _).mpr (actual_plane_vector_harmonic a t ((V_mem _ _).mp P)))

def symHarmFour (n:ℕ):FourCircle (SH n):=
  subFour tensorFour (SH n) (fun a t T P=>⟨actual_plane_tensor_harmonic a t P.1,
    actual_plane_tensor_symmetric a t P.2⟩)

theorem trace_equivariant (n:ℕ):Equivariant (symHarmFour n) (scalarHarmFour n) (traceMap n):=by
  intro a t T
  exact Subtype.ext (actual_plane_tensor_trace a t T.val)

theorem vec_div_equivariant (n:ℕ):Equivariant (vectorHarmFour (n+1)) (scalarHarmFour n) (vecDivMap n):=by
  intro a t v
  exact Subtype.ext (actual_plane_vector_div a t v.val)

def stfFour (n:ℕ):FourCircle (STF n):=
  kerFour (symHarmFour n) (scalarHarmFour n) (traceMap n) (trace_equivariant n)

def vdFour (n:ℕ):FourCircle (VD n):=
  kerFour (vectorHarmFour (n+1)) (scalarHarmFour n) (vecDivMap n) (vec_div_equivariant n)

theorem tensor_div_equivariant (n:ℕ):Equivariant (stfFour (n+2)) (vectorHarmFour (n+1)) (tensorDivMap n):=by
  intro a t T
  exact Subtype.ext (funext (actual_plane_tensor_div a t (STFField _ T)))

def sdFour (n:ℕ):FourCircle (SD n):=
  kerFour (stfFour (n+2)) (vectorHarmFour (n+1)) (tensorDivMap n) (tensor_div_equivariant n)

theorem normal_equivariant (n:ℕ):Equivariant (sdFour n) (vdFour (n+2)) (normalMap n):=by
  intro a t T
  exact Subtype.ext (Subtype.ext (funext (actual_plane_tensor_normal a t (SDField n T))))

def ttFour (n:ℕ):FourCircle (TTKer n):=
  kerFour (sdFour n) (vdFour (n+2)) (normalMap n) (normal_equivariant n)

end D4FluxActualTensorCartanPhysicalActions
#print axioms AdS4CFT3.D4FluxActualTensorCartanPhysicalActions.normal_equivariant
#print axioms AdS4CFT3.D4FluxActualTensorCartanPhysicalActions.tensor_div_equivariant
