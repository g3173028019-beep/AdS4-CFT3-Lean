import AdS4CFT3.D4FluxActualTensorCartanSlotRank
import AdS4CFT3.D4FluxActualCartanScalarResidueSplit

/-! # Fully explicit original TT four-plane residue multiplicity

Combine the original projected physical trace/divergence/
tangency rank sequence, true null coframe symmetric pair
and vector rank products, and the genuine scalar harmonic
null residue kernel's finite sum. This is the actual
integer dimension of the physical TT polynomial kernel at
degree n+2 for arbitrary four plane cyclic characters.
No full SO(8) character multiplicity is imported.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanExplicitResidueRank
open D4FluxActualTensorCartanSlotRank (vectorShift tensorShift actual_TT_shifted_joint_rank)
open D4FluxActualTensorCartanRankSequence (htt hs)
open D4FluxActualCartanScalarResidueSplit (scalarMultiplicity actual_scalar_joint_finite_sum Window)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

local instance (n k:ℕ) (q:Fin 4→ℤ):Fintype (Window n k q):=
  inferInstanceAs (Fintype {r:Fin 4→ℤ//r∈D4FluxActualCartanScalarResidueWindow.weightWindow n k q})
local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})

def scalarResidueRank (n k:ℕ) (q:Fin 4→ℤ):ℕ:=∑r:Window n k q,scalarMultiplicity n r.val

def symmetricCount (n k:ℕ) (q:Fin 4→ℤ):ℕ:=
  ∑p:Upper Axis,scalarResidueRank (n+2) k (tensorShift q p.val)

def lowerVectorCount (n k:ℕ) (q:Fin 4→ℤ):ℕ:=
  ∑i:Axis,scalarResidueRank (n+1) k (vectorShift q i)

def upperVectorCount (n k:ℕ) (q:Fin 4→ℤ):ℕ:=
  ∑i:Axis,scalarResidueRank (n+3) k (vectorShift q i)

theorem actual_TT_residue_rank_add (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    htt n k q+lowerVectorCount n k q+upperVectorCount n k q=symmetricCount n k q:=by
  have E:=actual_TT_shifted_joint_rank n hk q
  simp only [actual_scalar_joint_finite_sum _ hk] at E
  exact E

theorem actual_TT_explicit_residue_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    htt n k q=symmetricCount n k q-lowerVectorCount n k q-upperVectorCount n k q:=by
  have E:=actual_TT_residue_rank_add n hk q
  omega

end D4FluxActualTensorCartanExplicitResidueRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanExplicitResidueRank.actual_TT_explicit_residue_rank
