import AdS4CFT3.D4FluxActualCartanScalarResidueSingleton
import AdS4CFT3.D4FluxActualTensorCartanSlotRank

/-! # Exact stable four-plane TT multiplicity

For k>n+4+|q|₁ every scalar entry of the actual TT
rank sequence is already at its true individual-weight
multiplicity. The real one-slot and two-slot weights shift
the ℓ¹ bound by at most one or two. Hence the actual
finite joint TT rank stabilizes to the short 36-minus-8-minus-8
closed binomial expression. The separate continuous
membership equivalence is geometric, not assumed here.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanStableMultiplicity
open D4FluxActualCartanScalarResidueSingleton (exact_scalar_residue_stabilization)
open D4FluxActualCartanScalarResidueSplit (scalarMultiplicity)
open D4FluxActualTensorCartanSlotRank (vectorShift tensorShift actual_TT_shifted_joint_rank)
open D4FluxActualTensorCartanRankSequence (htt hs)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem actual_slot_abs_sum : ∀i:Axis,(∑a:Fin 4,(slotPlaneWeight a i).natAbs)=1:=by decide

theorem vector_shift_abs_bound (q:Fin 4→ℤ) (i:Axis):
    absWeight (vectorShift q i)≤absWeight q+1:=by
  unfold absWeight vectorShift
  rw [←actual_slot_abs_sum i,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _=>Int.natAbs_sub_le _ _)

theorem tensor_shift_abs_bound (q:Fin 4→ℤ) (ij:Axis×Axis):
    absWeight (tensorShift q ij)≤absWeight q+2:=by
  have E:tensorShift q ij=vectorShift (vectorShift q ij.1) ij.2:=by
    funext a
    unfold tensorShift vectorShift
    ring
  rw [E]
  have A:=vector_shift_abs_bound q ij.1
  have B:=vector_shift_abs_bound (vectorShift q ij.1) ij.2
  omega

local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})

def stableMultiplicity (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  (∑p:Upper Axis,scalarMultiplicity (n+2) (tensorShift q p.val))-
    (∑i:Axis,scalarMultiplicity (n+1) (vectorShift q i))-
    (∑i:Axis,scalarMultiplicity (n+3) (vectorShift q i))

theorem actual_TT_stable_multiplicity (n k:ℕ) (q:Fin 4→ℤ) (B:n+4+absWeight q<k):
    htt n k q=stableMultiplicity n q:=by
  have T:=actual_TT_shifted_joint_rank n (show 0<k by omega) q
  have L:∀i:Axis,hs (n+1) k (vectorShift q i)=scalarMultiplicity (n+1) (vectorShift q i):=by
    intro i
    exact exact_scalar_residue_stabilization _ _ _ (by have E:=vector_shift_abs_bound q i;omega)
  have U:∀i:Axis,hs (n+3) k (vectorShift q i)=scalarMultiplicity (n+3) (vectorShift q i):=by
    intro i
    exact exact_scalar_residue_stabilization _ _ _ (by have E:=vector_shift_abs_bound q i;omega)
  have S:∀p:Upper Axis,hs (n+2) k (tensorShift q p.val)=scalarMultiplicity (n+2) (tensorShift q p.val):=by
    intro p
    exact exact_scalar_residue_stabilization _ _ _ (by have E:=tensor_shift_abs_bound q p.val;omega)
  simp only [L,U,S] at T
  unfold stableMultiplicity
  omega

end D4FluxActualTensorCartanStableMultiplicity
#print axioms AdS4CFT3.D4FluxActualTensorCartanStableMultiplicity.actual_TT_stable_multiplicity
