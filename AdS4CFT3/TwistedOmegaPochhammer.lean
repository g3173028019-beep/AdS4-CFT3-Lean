import AdS4CFT3.TwistedOmegaSpectrum
import AdS4CFT3.TwistedABJMMatter
/-! The finite q-Pochhammer form of the Ω-refined A-twisted determinant,
including **negative** magnetic index and p=0, and its unrefined
specialization. The individual angular numerator phases cancel because
the genuine SU(2) weights come in opposite pairs. -/
noncomputable section
namespace AdS4CFT3.TwistedOmegaPochhammer
open Complex TwistedCircleProduct TwistedChiralFactor TwistedOmegaSpectrum TwistedABJMMatter
open scoped BigOperators
def pochNat (x q:ℂ) (n:ℕ):ℂ:=∏j:Fin n,(1-x*q^j.val)
def poch (x q:ℂ) (p:ℤ):ℂ:=if p<0 then (pochNat (x*q^p) q p.natAbs)⁻¹ else pochNat x q p.natAbs
theorem mag_rev (n:ℕ) (j:Fin n):mag n (Fin.rev j)= -mag n j:=by
  unfold mag;simp only [Fin.val_rev];have:=j.isLt;omega
theorem mag_sum (n:ℕ):∑j:Fin n,mag n j=0:=by
  have h:=Equiv.sum_comp (@Fin.revPerm n) (mag n)
  simp only [Fin.revPerm_apply,mag_rev,Finset.sum_neg_distrib] at h;omega
private theorem zprod {ι:Type*} (S:Finset ι) (f:ι→ℤ) {z:ℂ} (h:z≠0):∏j∈S,z^(f j)=z^(∑j∈S,f j):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert a s hn ih=>simp [hn,ih,zpow_add₀ h]
theorem half_zsmul (ω:ℂ) (w:ℤ):half (ω*w)=(half ω)^w:=by
  unfold half;rw [←exp_mul_intCast];congr 1;ring
theorem fug_zsmul (ω:ℂ) (w:ℤ):fugacity (ω*w)=(fugacity ω)^w:=by
  unfold fugacity;rw [←exp_mul_intCast];congr 1;ring
theorem wstep (n:ℕ) (j:Fin n) (u ω:ℂ):weight (shift n j u ω)=
    half u*(half ω)^(mag n j)/(1-(fugacity u*(fugacity ω)^(1-(n:ℤ)))*((fugacity ω)^2)^j.val):=by
  unfold weight shift;rw [half_add,f_add,half_zsmul,fug_zsmul]
  have h:mag n j=(1-(n:ℤ))+2*(j.val:ℤ):=by unfold mag;ring
  have k:((fugacity ω)^2)^j.val=(fugacity ω)^(2*(j.val:ℤ)):=by rw [zpow_mul,zpow_natCast];rfl
  rw [h,zpow_add₀ (fne ω),k];ring
theorem positive_product (n:ℕ) (u ω:ℂ):
    (∏j:Fin n,weight (shift n j u ω))=(half u)^n/pochNat (fugacity u*(fugacity ω)^(1-(n:ℤ))) ((fugacity ω)^2) n:=by
  simp_rw [wstep];rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,zprod _ _ (half_ne _),mag_sum]
  simp [pochNat]
theorem closed (p:ℤ) (u ω:ℂ):answer p u ω=(half u)^p/
    poch (fugacity u*(fugacity ω)^(1-p)) ((fugacity ω)^2) p:=by
  rw [answer,Finset.prod_zpow,positive_product]
  rcases lt_trichotomy p 0 with h|h|h
  · have m:(p.natAbs:ℤ)= -p:=by omega
    have corr:(fugacity u*(fugacity ω)^(1-p))*((fugacity ω)^2)^p=fugacity u*(fugacity ω)^(1-(p.natAbs:ℤ)):=by
      have k:((fugacity ω)^2)^p=(fugacity ω)^((2:ℤ)*p):=by rw [zpow_mul];rfl
      rw [k,mul_assoc,←zpow_add₀ (fne ω)];congr 2;omega
    rw [poch,if_pos h,corr,Int.sign_eq_neg_one_of_neg h,zpow_neg_one,inv_div,div_inv_eq_mul,
      show (half u)^p=((half u)^p.natAbs)⁻¹ by rw [←zpow_natCast,m,zpow_neg,inv_inv]]
    ring
  · subst p;simp [poch,pochNat]
  · have m:(p.natAbs:ℤ)=p:=by omega
    rw [poch,if_neg (not_lt.mpr h.le),Int.sign_eq_one_of_pos h,zpow_one,m,←zpow_natCast,m]
theorem unrefined (p:ℤ) (u:ℂ):answer p u 0=(weight u)^p:=by
  simp only [answer,shift,zero_mul,add_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←zpow_natCast,←zpow_mul];congr 1
  rcases lt_trichotomy p 0 with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg h];omega
  · subst p;rfl
  · rw [Int.sign_eq_one_of_pos h];omega
end AdS4CFT3.TwistedOmegaPochhammer
#print axioms AdS4CFT3.TwistedOmegaPochhammer.closed
#print axioms AdS4CFT3.TwistedOmegaPochhammer.unrefined
