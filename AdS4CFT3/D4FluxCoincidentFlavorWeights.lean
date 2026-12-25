import AdS4CFT3.D4FluxRankTwoGroundCharacter

/-! # Weight decomposition used by the enhanced U(2) monopole projection

Retain the whole SU(2) flavor character, including the ±1 fugacities.
An actual finite pair of boson occupation numbers gives consecutive
weights, while adjacent doublets give the multiplicity-one
Clebsch–Gordan sum. The finite support form below is designed for the
Haar projected ground sector, including its zero-charge endpoints. -/
noncomputable section
namespace AdS4CFT3.D4FluxCoincidentFlavorWeights
open Finset Complex
open D4FluxRankTwoGroundCharacter (chi hom cancel)
def w (m i:ℕ) (r:ℂ):ℂ:=r^(2*(i:ℤ)-(m:ℤ))
theorem eigenweights (m:ℕ) {r:ℂ} (nz:r≠0):chi m r=∑i∈Finset.range (m+1),w m i r:=by
  unfold chi hom;apply Finset.sum_congr rfl;intro i hi
  have h:i≤m:=by have q:=Finset.mem_range.mp hi;omega
  calc
    r^i*r⁻¹^(m-i)=r^(i:ℤ)*r^(-((m-i:ℕ):ℤ)):=by simp
    _=r^((i:ℤ)+ -((m-i:ℕ):ℤ)) := (zpow_add₀ nz ..).symm
    _=w m i r:=by unfold w;congr 1;omega
theorem ordered (a b:ℕ) (h:b≤a) {r:ℂ} (nz:r≠0):
    chi a r*chi b r=∑j∈Finset.range (b+1),chi (a+b-2*j) r := by
  induction b generalizing a with
  | zero=>simp [D4FluxRankTwoGroundCharacter.zero]
  | succ b ih=>
    have f:=cancel (a-(b+1)) b r nz
    have aa:(a-(b+1))+b+1=a:=by omega
    have ab:(a-(b+1))+b+2=a+1:=by omega
    rw [aa,ab] at f
    rw [Finset.sum_range_succ]
    have w:=ih (a+1) (by omega)
    have id:a+1+b=a+(b+1):=by omega
    rw [id] at w
    rw [show a+(b+1)-2*(b+1)=a-(b+1) by omega]
    linear_combination f+w
theorem product {m p:ℕ} (hp:p≤m) {r:ℂ} (nz:r≠0):
    chi p r*chi (m-p) r=∑j∈Finset.range (min p (m-p)+1),chi (m-2*j) r := by
  rcases le_total p (m-p) with h|h
  · rw [min_eq_left h,mul_comm,ordered (m-p) p h nz,Nat.sub_add_cancel hp]
  · rw [min_eq_right h,ordered p (m-p) h nz,Nat.add_sub_of_le hp]
theorem tabulated {m p:ℕ} (hp:p≤m) {r:ℂ} (nz:r≠0):
    chi p r*chi (m-p) r=
      ∑j∈Finset.range (m+1),if j≤p ∧ j≤m-p then chi (m-2*j) r else 0 := by
  classical
  rw [product hp nz,←Finset.sum_filter]
  congr 1
  ext j;simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  omega
theorem string {m j:ℕ} (hj:2*j≤m) {r:ℂ} (nz:r≠0):
    (∑p∈Finset.Ico j (m-j+1),w m p r)=chi (m-2*j) r := by
  rw [eigenweights _ nz,Finset.sum_Ico_eq_sum_range]
  have C:m-j+1-j=m-2*j+1:=by omega
  rw [C];apply Finset.sum_congr rfl;intro p _
  unfold w;congr 1;push_cast;omega
theorem sum_row (m j:ℕ) {r:ℂ} (nz:r≠0):
    (∑p∈Finset.range (m+1),if j≤p ∧ j≤m-p then w m p r else 0)=
    if 2*j≤m then chi (m-2*j) r else 0 := by
  classical
  by_cases H:2*j≤m
  · rw [if_pos H,←string H nz,←Finset.sum_filter]
    congr 1;ext p;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
  · rw [if_neg H];apply Finset.sum_eq_zero;intro p hp;rw [if_neg]
    have h:=Finset.mem_range.mp hp;omega
end AdS4CFT3.D4FluxCoincidentFlavorWeights
#print axioms AdS4CFT3.D4FluxCoincidentFlavorWeights.tabulated
#print axioms AdS4CFT3.D4FluxCoincidentFlavorWeights.sum_row
