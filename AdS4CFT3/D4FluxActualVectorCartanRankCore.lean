import AdS4CFT3.D4FluxActualVectorCartanNormalSection
import AdS4CFT3.D4FluxActualTensorCartanSlotRank

/-! # Original transverse vector joint Cartan exact rank

On the genuine original two-stage vector kernel, the true
divergence and normal surjections are already verified
four-plane intertwiners. Apply the checked joint rank-nullity
identity to these two maps, and the actual one-slot shifted
scalar product. This yields the exact original transverse
harmonic vector joint rank with only the necessary local
rank-map interfaces.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorCartanRankCore
open D4FluxActualVectorCartanNormalSection
open D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanReynolds (jointFixed)
open D4FluxActualTensorCartanJointRank (joint_rank_add)
open D4FluxActualTensorCartanRankSequence (hs hv)
open D4FluxActualTensorCartanSlotRank (vectorShift vector_joint_rank)
open D4FluxActualTensorRankMaps
open D4FluxActualTensorRankMapInstances
open D4FluxActualTensorHarmonicCoordinates
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def transRank (n k:ℕ) (q:Fin 4→ℤ):ℕ:=
  Module.finrank ℂ (jointFixed (transverseFour n) k q)

theorem exact_transverse_joint_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    transRank n k q+hs n k q+hs (n+2) k q=hv (n+1) k q:=by
  have D:=joint_rank_add (vectorHarmFour (n+1)) (scalarHarmFour n) (vecDivMap n)
    (vec_div_equivariant n) (vecDiv_surj n) hk q
  have N:=joint_rank_add (vdFour n) (scalarHarmFour (n+2)) (vectorNormalMap n)
    (actual_vector_normal_equivariant n) (actual_vector_normal_surj n) hk q
  change hs n k q+Module.finrank ℂ (jointFixed (vdFour n) k q)=hv (n+1) k q at D
  change hs (n+2) k q+transRank n k q=Module.finrank ℂ (jointFixed (vdFour n) k q) at N
  omega

theorem exact_transverse_shifted_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    transRank n k q+hs n k q+hs (n+2) k q=∑i:Axis,hs (n+1) k (vectorShift q i):=by
  rw [←vector_joint_rank]
  exact exact_transverse_joint_rank n hk q

end D4FluxActualVectorCartanRankCore
#print axioms AdS4CFT3.D4FluxActualVectorCartanRankCore.exact_transverse_shifted_rank
