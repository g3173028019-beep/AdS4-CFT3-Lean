import AdS4CFT3.D4FluxActualScalarExplicitResidues
import AdS4CFT3.D4FluxActualCoexactLensLayers
import AdS4CFT3.D4FluxActualDeckSignedRank
import AdS4CFT3.D4FluxActualTensorLowestLensRankArithmetic

/-! # Exact cyclic lens angular ranks for every actual bosonic field type

All angular coefficients are the true finite Haar lens layers
of the corresponding scalar, coexact one- and two-form, signed
three-form and internal TT weak spectra. Record their verified
genuine residue dimensions in a single dictionary. Scalar
multiplicities are explicit binomial sums, vector multiplicities
are true closed/coclosed differential kernel residue counts,
three-form multiplicities use the true signed kernels, and
the internal TT rank follows from the actual four-map
equivariant differential sequence and real null-slot counts.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
namespace AdS4CFT3.D4FluxActualBosonLensAngularRankJoin
open D4FluxActualCoexactLensLayers (quotientLayer quotient_rank sourceWindow)
open D4FluxActualFiniteChargeSubspaceDecomposition (residues)
open D4FluxActualJointChargeRecurrence (jointRank)
open D4FluxActualDeckSignedRank (lensAngularLayer lensAngular_rank)
open D4FluxActualSignedChargeDecomposition (signedCharge)
open D4FluxActualScalarExplicitResidues (allowed biformRank explicit_scalar_lens_rank)
open D4FluxActualTensorChargedRankSequence (hs)
open D4FluxActualTensorChargedRankFormula (explicit_TT_lens_rank)
open D4FluxActualTensorLowestLensRanks (scalar_hs_formula scalarCount)
open D4FluxActualWeakTensorTTCompleteness (physical physical_low_zero)

def scalarRank (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (D4FluxActualScalarWeakLensTower.lens n k m)
def oneRank (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (quotientLayer n 1 k m)
def twoRank (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (quotientLayer n 2 k m)
def threeRank (n k:ℕ) (h:Bool) (m:ℤ):ℕ:=Module.finrank ℂ (lensAngularLayer n k h m)
def tensorRank (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (D4FluxActualTensorHaarLensSpectrum.lens n k m)
def scalarResidue (n k:ℕ) (m:ℤ):ℕ:=∑a∈allowed n k m,biformRank a (n-a)
def oneResidue (n k:ℕ) (m:ℤ):ℕ:=∑q∈residues (sourceWindow n 1) k m,jointRank n 2 q
def twoResidue (n k:ℕ) (m:ℤ):ℕ:=∑q∈residues (sourceWindow n 2) k m,jointRank n 3 q
def threeResidue (n k:ℕ) (h:Bool) (m:ℤ):ℕ:=
  ∑q∈D4FluxActualSignedChargeDecomposition.residues n k m,Module.finrank ℂ (signedCharge n h q)
def tensorResidue (ℓ k:ℕ) (m:ℤ):ℕ:=
  if 2≤ℓ then
    10*scalarResidue ℓ k (m-2)+16*scalarResidue ℓ k m+10*scalarResidue ℓ k (m+2)-
      (4*scalarResidue (ℓ-1) k (m-1)+4*scalarResidue (ℓ-1) k (m+1)+
       4*scalarResidue (ℓ+1) k (m-1)+4*scalarResidue (ℓ+1) k (m+1))
  else 0
theorem scalar_exact (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):scalarRank n k m=scalarResidue n k m:=
  explicit_scalar_lens_rank n hk m
theorem one_exact (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):oneRank n k m=oneResidue n k m:=
  quotient_rank n 1 k m hk
theorem two_exact (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):twoRank n k m=twoResidue n k m:=
  quotient_rank n 2 k m hk
theorem three_exact (n:ℕ) {k:ℕ} (hk:0<k) (h:Bool) (m:ℤ):threeRank n k h m=threeResidue n k h m:=
  lensAngular_rank n k h m hk
theorem tensor_low {n:ℕ} (hn:n<2) (k:ℕ) (m:ℤ):tensorRank n k m=0:=by
  have E:D4FluxActualTensorHaarLensSpectrum.lens n k m=⊥:=by
    unfold D4FluxActualTensorHaarLensSpectrum.lens
    rw [physical_low_zero n hn,bot_inf_eq]
  rw [tensorRank,E,finrank_bot]
theorem tensor_exact (ℓ:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):tensorRank ℓ k m=tensorResidue ℓ k m:=by
  by_cases H:2≤ℓ
  · obtain ⟨n,rfl⟩:∃n:ℕ,ℓ=n+2:=⟨ℓ-2,by omega⟩
    have E:=explicit_TT_lens_rank n hk m
    have F (r:ℕ) (q:ℤ):hs r k q=scalarResidue r k q:=scalar_hs_formula r hk q
    simp only [F] at E
    unfold tensorRank tensorResidue
    rw [if_pos (by omega:2≤n+2),show n+2-1=n+1 by omega,show n+2+1=n+3 by omega]
    apply Nat.eq_sub_of_add_eq
    simpa only [Nat.add_assoc] using E
  · rw [tensorResidue,if_neg H,tensor_low (by omega)]
end D4FluxActualBosonLensAngularRankJoin
#print axioms AdS4CFT3.D4FluxActualBosonLensAngularRankJoin.tensor_exact
