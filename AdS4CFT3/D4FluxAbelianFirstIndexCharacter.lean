import AdS4CFT3.D4FluxAbelianFirstFockSpace
import AdS4CFT3.D4FluxRankTwoGroundCharacter

/-! # The first *signed* coefficient of a single-color monopole

Two matter doublets have opposite bifundamental orientations.
A fermion with the same gauge charge as a positive scalar carries
the *other* SU(2) flavor, as in the localized ABJM letter index.
The bosonic and fermionic contributions are obtained by summing
over all finite Pauli-respecting occupations from the exact
bijection. Their interior SU(2) weights cancel and just the two
outer weights remain. This holds also at unrefined fugacities,
where division by the Weyl denominator would be invalid. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianFirstIndexCharacter
open D4FluxRankTwoGroundCharacter (hom chi peel one)
open D4FluxAbelianFirstFockSpace (Fock Labels First positiveF negativeF represent occupation boson fermion)
def orientationWeight (r:ℂ) (u v:ℕ):ℂ:=r^u*r⁻¹^v
def amplitude (r s:ℂ) (f:Fock):ℂ:=(-1:ℂ)^(positiveF f+negativeF f)*
  orientationWeight r f.a f.b*orientationWeight s f.c f.d*
  orientationWeight s f.fa.toNat f.fb.toNat*orientationWeight r f.fc.toNat f.fd.toNat
def vector (s:ℂ) (v:Bool):ℂ:=if v then s else s⁻¹
theorem bosonic_weight {p:ℕ} (r s:ℂ) (u:Fin (p+2)) (v:Bool):
    amplitude r s (boson u v)=orientationWeight r u.val (p+1-u.val)*vector s v := by
  cases v <;>simp [amplitude,boson,positiveF,negativeF,orientationWeight,vector]
theorem fermionic_weight {p:ℕ} (r s:ℂ) (u:Fin p) (v:Bool):
    amplitude r s (fermion u v)= -(orientationWeight r u.val (p-1-u.val)*vector s v) := by
  cases v <;>simp [amplitude,fermion,positiveF,negativeF,orientationWeight,vector]
def coefficient (p:ℕ) (r s:ℂ):ℂ:=∑x:First p,amplitude r s x.val
def lower (p:ℕ) (r:ℂ):ℂ:=∑u:Fin p,orientationWeight r u.val (p-1-u.val)
theorem forward (n:ℕ) (r:ℂ):(∑u:Fin (n+1),orientationWeight r u.val (n-u.val))=chi n r := by
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>r^i*r⁻¹^(n-i)) (n+1)
theorem subtraction (p:ℕ) (r s:ℂ):coefficient p r s=(chi (p+1) r-lower p r)*chi 1 s := by
  rw [coefficient,←Equiv.sum_comp (occupation p) (fun x:First p=>amplitude r s x.val)]
  change (∑q:Labels p,amplitude r s (represent p q).val)=_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [represent,bosonic_weight,fermionic_weight,Fintype.sum_bool,vector,ite_true,ite_false,Bool.false_eq_true]
  simp_rw [←mul_add,show ∀x y:ℂ,-x+ -y= -(x+y) by intros;ring,←mul_add]
  rw [Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.sum_mul,forward,←lower,one];ring
theorem peel_left (n:ℕ) (r s:ℂ):hom (n+1) r s=r*hom n r s+s^(n+1) := by
  unfold hom;rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,Nat.sub_zero,one_mul];congr 1
  apply Finset.sum_congr rfl;intro i hi
  rw [show n+1-(i+1)=n-i by omega,pow_succ];ring
theorem endpoints (p:ℕ) {r:ℂ} (hr:r≠0):
    chi (p+1) r-lower p r=r^(p+1)+r⁻¹^(p+1) := by
  cases p with
  | zero=>simp [lower,one]
  | succ n=>
    have L:lower (n+1) r=chi n r:=by simpa [lower] using forward n r
    rw [L];unfold chi;rw [peel,peel_left]
    have h:=inv_mul_cancel₀ hr
    rw [show r⁻¹*(r*hom n r r⁻¹+r⁻¹^(n+1))=hom n r r⁻¹+r⁻¹^(n+2) by rw [mul_add,←mul_assoc,h,one_mul,pow_succ (r⁻¹) (n+1)];ring]
    ring
theorem first_coefficient (p:ℕ) {r:ℂ} (hr:r≠0) (s:ℂ):
    coefficient p r s=(r^(p+1)+r⁻¹^(p+1))*(s+s⁻¹) := by rw [subtraction,endpoints p hr,one]
theorem unrefined (p:ℕ):coefficient p 1 1=4 := by rw [first_coefficient p one_ne_zero];simp;norm_num
end AdS4CFT3.D4FluxAbelianFirstIndexCharacter
#print axioms AdS4CFT3.D4FluxAbelianFirstIndexCharacter.first_coefficient
