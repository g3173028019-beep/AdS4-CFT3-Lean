import AdS4CFT3.D4FluxCoincidentFlavorWeights

/-! # Resolving the enhanced-node ground character into squares

With a repeated right magnetic eigenvalue the full U(2) Haar
difference leaves a finite weight sum over admissible occupations.
We evaluate the symmetrized Laurent polynomial (arXiv:1007.4560,
eqs. (2.20)–(2.21)), not a numerical sample. The multiplicity-one
Clebsch–Gordan interval then gives even or odd descending SU(2)
squares truncated exactly at zero or one. -/
noncomputable section
namespace AdS4CFT3.D4FluxCoincidentSquareSpectrum
open Finset Complex
open D4FluxRankTwoGroundCharacter (chi)
open D4FluxCoincidentFlavorWeights (w tabulated sum_row)
def projected (m:ℕ) (r:ℂ):ℂ:=∑p∈Finset.range (m+1),chi p r*chi (m-p) r*w m p r
def tower (m:ℕ) (r:ℂ):ℂ:=∑j∈Finset.range (m/2+1),chi (m-2*j) r^2
theorem square_tower (m:ℕ) {r:ℂ} (nz:r≠0):projected m r=tower m r:=by
  classical
  calc
    projected m r=∑p∈Finset.range (m+1),∑j∈Finset.range (m+1),
      (if j≤p ∧ j≤m-p then chi (m-2*j) r*w m p r else 0):=by
        apply Finset.sum_congr rfl;intro p hp
        rw [tabulated (show p≤m by have q:=Finset.mem_range.mp hp;omega) nz,Finset.sum_mul]
        apply Finset.sum_congr rfl;intro j _;split_ifs <;>simp
    _=∑j∈Finset.range (m+1),∑p∈Finset.range (m+1),
      (if j≤p ∧ j≤m-p then chi (m-2*j) r*w m p r else 0):=Finset.sum_comm
    _=∑j∈Finset.range (m+1),(if 2*j≤m then chi (m-2*j) r^2 else 0):=by
      apply Finset.sum_congr rfl;intro j _
      calc
        _=chi (m-2*j) r*∑p∈Finset.range (m+1),(if j≤p ∧ j≤m-p then w m p r else 0):=by
          rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;split_ifs <;>simp
        _=_:=by rw [sum_row m j nz];split_ifs <;>simp [sq]
    _=tower m r:=by
      unfold tower;rw [←Finset.sum_filter];congr 1
      ext j;simp only [Finset.mem_filter,Finset.mem_range];omega
theorem dimensions (m:ℕ):
    projected m 1=∑j∈Finset.range (m/2+1),((m-2*j+1:ℕ):ℂ)^2 := by
  rw [square_tower m one_ne_zero];simp only [tower,D4FluxRankTwoGroundCharacter.dimension]
end AdS4CFT3.D4FluxCoincidentSquareSpectrum
#print axioms AdS4CFT3.D4FluxCoincidentSquareSpectrum.square_tower
