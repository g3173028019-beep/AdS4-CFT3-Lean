import AdS4CFT3.D4FluxRankTwoGroundTransport

/-! # SU(2) character surviving the adjoint-root cancellation

A positive-occupation entry in the ground denominator is a doublet
of commuting scalar letters. Its coefficient is a complete homogeneous
two-variable polynomial, not the dimension alone. The two actual
minimal color flows have opposite signs. Subtracting them gives the
SU(2) product in arXiv:1007.4560, (2.12), also at r=±1 where the Weyl
quotient naively appears to divide by zero. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankTwoGroundCharacter
open Finset Complex
def hom (n:ℕ) (x y:ℂ):ℂ:=∑i∈Finset.range (n+1),x^i*y^(n-i)
def chi (n:ℕ) (r:ℂ):ℂ:=hom n r r⁻¹
theorem zero (r:ℂ):chi 0 r=1:=by simp [chi,hom]
theorem one (r:ℂ):chi 1 r=r+r⁻¹:=by simp [chi,hom,Finset.sum_range_succ];ring
theorem peel (n:ℕ) (x y:ℂ):hom (n+1) x y=y*hom n x y+x^(n+1) := by
  unfold hom;rw [Finset.sum_range_succ,Finset.mul_sum]
  simp only [Nat.sub_self,pow_zero,mul_one];congr 1
  apply Finset.sum_congr rfl;intro i hi
  have h:i≤n:=by have v:=Finset.mem_range.mp hi;omega
  rw [show n+1-i=n-i+1 by omega,pow_succ];ring
theorem rec (n:ℕ) (r:ℂ) (nz:r≠0):chi (n+2) r=(r+r⁻¹)*chi (n+1) r-chi n r := by
  unfold chi;rw [peel (n+1)]
  have v:=peel n r r⁻¹
  have e:r*r⁻¹=1:=mul_inv_cancel₀ nz
  rw [v,pow_succ r (n+1)]
  linear_combination -(hom n r r⁻¹)*e
/-- A determinant identity for adjacent symmetric powers; no division
    by r-r⁻¹ is needed at coincident flavor fugacities. -/
theorem cancel (a b:ℕ) (r:ℂ) (nz:r≠0):
    chi (a+b+1) r*chi (b+1) r-chi (a+b+2) r*chi b r=chi a r := by
  induction b with
  | zero=>rw [Nat.add_zero,zero,one,rec a r nz];ring
  | succ b ih=>
    change chi (a+b+2) r*chi (b+2) r-chi (a+b+3) r*chi (b+1) r=chi a r
    rw [rec b r nz,rec (a+b+1) r nz]
    linear_combination ih
def denominator (k s d h:ℕ) (r:ℂ):ℂ:=
  chi (k*s) r*chi (k*(s+d+h)) r*chi (k*d) r
def numerator (k s d h:ℕ) (r:ℂ):ℂ:=
  chi (k*s) r*chi (k*(s+d+h)+1) r*chi (k*d-1) r
theorem ground {k s d h:ℕ} (hk:0<k) (hd:0<d) {r:ℂ} (nz:r≠0):
    denominator k s d h r-numerator k s d h r=chi (k*s) r*chi (k*(s+h)) r := by
  obtain ⟨b,hb⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk hd).ne'
  have id:k*(s+d+h)=k*(s+h)+b+1:=by
    calc k*(s+d+h)=k*(s+h)+k*d:=by ring
         _=_:=by rw [hb];omega
  rw [denominator,numerator,id,hb]
  simp only [Nat.succ_sub_one];linear_combination chi (k*s) r*cancel (k*(s+h)) b r nz
theorem dimension (n:ℕ):chi n 1=(n+1:ℕ) := by simp [chi,hom]
theorem unrefined {k s d h:ℕ} (hk:0<k) (hd:0<d):
    denominator k s d h 1-numerator k s d h 1=((k*s+1:ℕ):ℂ)*((k*(s+h)+1:ℕ):ℂ) := by
  rw [ground hk hd one_ne_zero,dimension,dimension]
end AdS4CFT3.D4FluxRankTwoGroundCharacter
#print axioms AdS4CFT3.D4FluxRankTwoGroundCharacter.ground
