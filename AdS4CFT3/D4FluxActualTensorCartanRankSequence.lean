import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions

/-! # Actual TT four-plane rank-nullity exact sequence

In every joint independent finite plane character sector,
the physical symmetric harmonic tensor's trace, divergence
and normal maps, and the tangent vector's divergence map,
give their original exact rank sequences. The scalar
subtraction cancels against the scalar divergence target;
this is the actual TT joint rank recurrence at degree n+2,
and does not use a predicted Spin(8) representation dimension.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanRankSequence
open D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanJointRank (joint_rank_add)
open D4FluxActualTensorCartanReynolds (jointFixed)
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorRankMapInstances
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 200000

def hs (n k:ℕ) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (jointFixed (scalarHarmFour n) k q)
def hv (n k:ℕ) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (jointFixed (vectorHarmFour n) k q)
def ht (n k:ℕ) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (jointFixed (symHarmFour n) k q)
def htt (n k:ℕ) (q:Fin 4→ℤ):ℕ:=Module.finrank ℂ (jointFixed (ttFour n) k q)

theorem actual_TT_joint_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    htt n k q+hv (n+1) k q+hv (n+3) k q=ht (n+2) k q:=by
  have T:=joint_rank_add (symHarmFour (n+2)) (scalarHarmFour (n+2)) (traceMap (n+2))
    (trace_equivariant (n+2)) (trace_surj (n+2)) hk q
  have S:=joint_rank_add (stfFour (n+2)) (vectorHarmFour (n+1)) (tensorDivMap n)
    (tensor_div_equivariant n) (tensorDiv_surj n) hk q
  have V:=joint_rank_add (vectorHarmFour (n+3)) (scalarHarmFour (n+2)) (vecDivMap (n+2))
    (vec_div_equivariant (n+2)) (vecDiv_surj (n+2)) hk q
  have N:=joint_rank_add (sdFour n) (vdFour (n+2)) (normalMap n)
    (normal_equivariant n) (normalMap_surj n) hk q
  change hs (n+2) k q+Module.finrank ℂ (jointFixed (stfFour (n+2)) k q)=ht (n+2) k q at T
  change hv (n+1) k q+Module.finrank ℂ (jointFixed (sdFour n) k q)=
    Module.finrank ℂ (jointFixed (stfFour (n+2)) k q) at S
  change hs (n+2) k q+Module.finrank ℂ (jointFixed (vdFour (n+2)) k q)=hv (n+3) k q at V
  change Module.finrank ℂ (jointFixed (vdFour (n+2)) k q)+htt n k q=
    Module.finrank ℂ (jointFixed (sdFour n) k q) at N
  omega

end D4FluxActualTensorCartanRankSequence
#print axioms AdS4CFT3.D4FluxActualTensorCartanRankSequence.actual_TT_joint_rank
