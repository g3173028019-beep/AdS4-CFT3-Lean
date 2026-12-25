import AdS4CFT3.D4FluxCoincidentSquareSpectrum

/-! # Full repeated-flux Weyl numerator and the rank-two ground character

A repeated right magnetic eigenvalue leaves an entire U(2), whose
signed root factors must be divided by the order two of its Weyl
group. Retain both conjugate subtractions rather than keeping the
unprojected scalar weights. The resulting exact Laurent polynomial
does not depend on the common positive determinant offset b. -/
noncomputable section
namespace AdS4CFT3.D4FluxCoincidentWeylProjection
open Finset Complex
open D4FluxRankTwoGroundCharacter (chi hom peel rec)
open D4FluxCoincidentFlavorWeights (w)
open D4FluxCoincidentSquareSpectrum (projected tower square_tower)
theorem swapped (n:ℕ) (x y:ℂ):hom n x y=hom n y x:=by
  simpa only [hom,Nat.add_sub_cancel] using geom_sum₂_comm x y (n+1)
theorem powers (a:ℕ) (r:ℂ):
    r^(a+1)=chi (a+1) r-r⁻¹*chi a r ∧ r⁻¹^(a+1)=chi (a+1) r-r*chi a r := by
  unfold chi;constructor
  · rw [peel];ring
  · rw [swapped (a+1) r r⁻¹,peel,swapped a r⁻¹ r];ring
def haarRow (A B:ℕ) (r:ℂ):ℂ:=2*chi A r*chi B r-
  chi (A+1) r*chi (B-1) r-chi (A-1) r*chi (B+1) r
theorem adjacent (a b:ℕ) (r:ℂ) (nz:r≠0):
    haarRow (a+1) (b+1) r=r^(a+1)*r⁻¹^(b+1)+r⁻¹^(a+1)*r^(b+1) := by
  rw [(powers a r).1,(powers a r).2,(powers b r).1,(powers b r).2]
  simp only [haarRow,Nat.add_sub_cancel,rec a r nz,rec b r nz]
  linear_combination -2*chi a r*chi b r*(mul_inv_cancel₀ nz)
theorem projection_row {m b p:ℕ} (pb:p≤m) (hb:0<b) {r:ℂ} (nz:r≠0):
    haarRow (m+b-p) (b+p) r=w m p r+w m (m-p) r := by
  obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hb.ne'
  have A:m+(c+1)-p=(m-p+c)+1:=by omega
  have B:c+1+p=(c+p)+1:=by omega
  rw [A,B,adjacent _ _ _ nz]
  have powdiff (i j:ℕ): r^i*r⁻¹^j=r^((i:ℤ)-(j:ℤ)):=by
    simp [zpow_sub₀ nz,div_eq_mul_inv]
  rw [powdiff,mul_comm (r⁻¹^_) (r^_),powdiff,add_comm]
  unfold w;congr 1 <;>congr 1 <;>push_cast <;>omega
def index (m b:ℕ) (r:ℂ):ℂ:=
  2⁻¹*(∑p∈Finset.range (m+1),chi p r*chi (m-p) r*haarRow (m+b-p) (b+p) r)
theorem reflect (m:ℕ) (r:ℂ):
    (∑p∈Finset.range (m+1),chi p r*chi (m-p) r*w m (m-p) r)=projected m r := by
  unfold projected
  rw [←Finset.sum_range_reflect (fun p=>chi p r*chi (m-p) r*w m p r) (m+1)]
  apply Finset.sum_congr rfl;intro p hp
  have h:p≤m:=by have q:=Finset.mem_range.mp hp;omega
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self h];ring
theorem full_haar (m:ℕ) {b:ℕ} (hb:0<b) {r:ℂ} (nz:r≠0):index m b r=tower m r := by
  unfold index
  have E:(∑p∈Finset.range (m+1),chi p r*chi (m-p) r*haarRow (m+b-p) (b+p) r)=
    projected m r+(∑p∈Finset.range (m+1),chi p r*chi (m-p) r*w m (m-p) r):=by
    unfold projected;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro p hp
    rw [projection_row (show p≤m by have q:=Finset.mem_range.mp hp;omega) hb nz];ring
  rw [E,reflect,square_tower m nz];ring
end AdS4CFT3.D4FluxCoincidentWeylProjection
#print axioms AdS4CFT3.D4FluxCoincidentWeylProjection.full_haar
