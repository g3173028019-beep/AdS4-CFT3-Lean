import AdS4CFT3.D4FluxActualOneFormCartanHaarEquiv
import AdS4CFT3.D4FluxActualVectorCartanRankCore
import AdS4CFT3.D4FluxActualTensorCartanExplicitResidueRank
import AdS4CFT3.D4FluxActualTensorCartanStableMultiplicity

/-! # Actual coexact one-form Haar Cartan residue rank

Transport the original genuine vector two-stage exact
rank sequence through the faithful actual coexact Haar
one-form equivalence. Each actual scalar rank is its true
finite residue binomial sum. At sufficiently large joint
cyclic level every scalar term stabilizes to its true
continuous integer scalar harmonic multiplicity. The
continuous geometric equality itself is a separate theorem.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanExplicitRank
open D4FluxActualOneFormCartanHaarEquiv (physicalOneJoint jointOneHaarEquiv)
open D4FluxActualVectorCartanRankCore (transRank exact_transverse_shifted_rank)
open D4FluxActualTensorCartanExplicitResidueRank (scalarResidueRank)
open D4FluxActualTensorCartanSlotRank (vectorShift)
open D4FluxActualCartanScalarResidueSplit (scalarMultiplicity actual_scalar_joint_finite_sum)
open D4FluxActualCartanScalarResidueSingleton (exact_scalar_residue_stabilization)
open D4FluxActualTensorCartanStableMultiplicity (vector_shift_abs_bound)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorCartanRankSequence (hs)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def oneResidueMultiplicity (n k:ℕ) (q:Fin 4→ℤ):ℕ:=
  (∑i:Axis,scalarResidueRank (n+1) k (vectorShift q i))-
    scalarResidueRank n k q-scalarResidueRank (n+2) k q

def oneStableMultiplicity (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  (∑i:Axis,scalarMultiplicity (n+1) (vectorShift q i))-
    scalarMultiplicity n q-scalarMultiplicity (n+2) q

theorem actual_Haar_one_residue_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    Module.finrank ℂ (physicalOneJoint n k q)=oneResidueMultiplicity n k q:=by
  rw [←(jointOneHaarEquiv n k q).finrank_eq]
  change transRank n k q=oneResidueMultiplicity n k q
  have E:=exact_transverse_shifted_rank n hk q
  simp only [actual_scalar_joint_finite_sum _ hk] at E
  change transRank n k q+scalarResidueRank n k q+scalarResidueRank (n+2) k q=
    ∑i:Axis,scalarResidueRank (n+1) k (vectorShift q i) at E
  unfold oneResidueMultiplicity
  omega

theorem actual_Haar_one_stable_rank (n k:ℕ) (q:Fin 4→ℤ) (B:n+2+absWeight q<k):
    Module.finrank ℂ (physicalOneJoint n k q)=oneStableMultiplicity n q:=by
  rw [←(jointOneHaarEquiv n k q).finrank_eq]
  change transRank n k q=oneStableMultiplicity n q
  have E:=exact_transverse_shifted_rank n (show 0<k by omega) q
  have N:=exact_scalar_residue_stabilization n k q (by omega)
  have U:=exact_scalar_residue_stabilization (n+2) k q B
  have S:∀i:Axis,hs (n+1) k (vectorShift q i)=scalarMultiplicity (n+1) (vectorShift q i):=by
    intro i
    exact exact_scalar_residue_stabilization _ _ _ (by have W:=vector_shift_abs_bound q i;omega)
  rw [N,U] at E
  simp only [S] at E
  unfold oneStableMultiplicity
  omega

end D4FluxActualOneFormCartanExplicitRank
#print axioms AdS4CFT3.D4FluxActualOneFormCartanExplicitRank.actual_Haar_one_residue_rank
#print axioms AdS4CFT3.D4FluxActualOneFormCartanExplicitRank.actual_Haar_one_stable_rank
