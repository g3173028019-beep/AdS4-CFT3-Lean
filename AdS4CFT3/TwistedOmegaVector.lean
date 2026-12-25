import AdS4CFT3.TwistedOmegaPochhammer
/-! The Ω-resolved opposite-root cancellation.  In the usual Higgs
localization interface off-diagonal vector/ghost modes contribute as
R=2 charged chirals up to a flux sign.  The sign relative to the
Weyl-normalized root determinant and its two surviving endpoint modes
are computed, not hidden in a convention. -/
noncomputable section
namespace AdS4CFT3.TwistedOmegaVector
open Complex TwistedCircleProduct TwistedChiralFactor TwistedABJMMatter TwistedOmegaSpectrum TwistedOmegaPochhammer
open scoped BigOperators
def tower (n:ℕ) (u ω:ℂ):ℂ:=∏j:Fin n,weight (shift n j u ω)
def safe (n:ℕ) (u ω:ℂ):Prop:=∀w:ℤ,|w|≤(n:ℤ)→ regular (u+ω*w)
theorem tower_ne {n:ℕ} {u ω:ℂ} (h:safe n u ω):tower n u ω≠0:=by
  apply Finset.prod_ne_zero_iff.mpr;intro j _;apply off_poles;unfold shift;apply h
  have:=j.isLt;unfold mag;exact abs_le.mpr (by constructor <;>omega)
theorem safe_mono {a b:ℕ} {u ω:ℂ} (h:safe b u ω) (le:a≤b):safe a u ω:=
  fun w hw=>h w (hw.trans (by exact_mod_cast le))
theorem reg_neg {u:ℂ} (h:regular u):regular (-u):=by
  intro k z;apply h (-k);push_cast;linear_combination -z
theorem safe_neg {n:ℕ} {u ω:ℂ} (h:safe n u ω):safe n (-u) ω:=by
  intro w hw;convert reg_neg (h (-w) (by simpa using hw)) using 1;push_cast;ring
theorem weight_neg (u:ℂ):weight (-u)= -weight u:=by
  rw [inverse_denom,inverse_denom,show denom (-u)= -denom u by simp [denom,neg_div] <;>ring,inv_neg]
theorem reverse_tower (n:ℕ) (u ω:ℂ):tower n (-u) ω=(-1:ℂ)^n*tower n u ω:=by
  have W (j:Fin n):weight (shift n j (-u) ω)=(-1:ℂ)*weight (shift n (Fin.rev j) u ω):=by
    rw [shift,shift,mag_rev,show (-(u:ℂ)+ω*(mag n j:ℂ))= -(u+ω*((-mag n j:ℤ):ℂ)) by push_cast;ring,weight_neg,neg_one_mul]
  unfold tower;simp_rw [W];rw [Finset.prod_mul_distrib];simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply congrArg (fun b:ℂ=>(-1:ℂ)^n*b);exact Equiv.prod_comp (@Fin.revPerm n) (fun j=>weight (shift n j u ω))
theorem sandwich (n:ℕ) (u ω:ℂ):tower (n+2) u ω=
    weight (u-ω*((n:ℂ)+1))*tower n u ω*weight (u+ω*((n:ℂ)+1)):=by
  have fst:shift (n+2) 0 u ω=u-ω*((n:ℂ)+1):=by simp [shift,mag] <;>ring_nf <;>simp
  have last:shift (n+2) (Fin.last n).succ u ω=u+ω*((n:ℂ)+1):=by simp [shift,mag] <;>ring_nf <;>simp
  have mid (i:Fin n):shift (n+2) i.castSucc.succ u ω=shift n i u ω:=by simp [shift,mag] <;>ring_nf <;>simp
  unfold tower;rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc];simp only [fst,last,mid,mul_assoc]
theorem nat_answer (n:ℕ) (u ω:ℂ):answer (n:ℤ) u ω=tower n u ω ∧ answer (-(n:ℤ)) u ω=(tower n u ω)⁻¹:=by
  cases n with
  | zero=>simp [answer,tower]
  | succ n=>
    have hp:0<((n+1:ℕ):ℤ):=by positivity
    have hn: -((n+1:ℕ):ℤ)<0:=neg_neg_of_pos hp
    change (∏j:Fin (n+1),(weight (shift _ j u ω))^(((n+1:ℕ):ℤ).sign))=_ ∧ (∏j:Fin (n+1),(weight (shift _ j u ω))^((-((n+1:ℕ):ℤ)).sign))=_
    rw [Int.sign_eq_one_of_pos hp,Int.sign_eq_neg_one_of_neg hn];simp only [zpow_one,zpow_neg_one,Finset.prod_inv_distrib,tower,and_self]

def WeylRoot (n:ℕ) (u ω:ℂ):ℂ:=(fugacity ω)^(-(n:ℤ))*(1-fugacity u*(fugacity ω)^n)*(1-(fugacity u)⁻¹*(fugacity ω)^n)
def rootPair (m:ℤ) (u ω:ℂ):ℂ:=answer (m-1) u ω*answer (-m-1) (-u) ω
theorem endpoints (n:ℕ) (u ω:ℂ):
    (weight (u-ω*(n:ℂ))*weight (u+ω*(n:ℂ)))⁻¹= -WeylRoot n u ω:=by
  rw [mul_inv,inverse_denom,inverse_denom,inv_inv,inv_inv,holonomy,holonomy,show u-ω*(n:ℂ)=u+ -(ω*(n:ℂ)) by ring,f_add,half_add,f_add,half_add,
    f_neg,half_neg,show ω*(n:ℂ)=ω*((n:ℤ):ℂ) from rfl,fug_zsmul,half_zsmul]
  unfold WeylRoot
  simp only [zpow_natCast,zpow_neg]
  let z:=fugacity u;let a:=half u;let b:=(half ω)^n;let t:=(fugacity ω)^n
  change (1-z*t⁻¹)/(a*b⁻¹)*((1-z*t)/(a*b))= -(t⁻¹*(1-z*t)*(1-z⁻¹*t))
  have nz:z≠0:=fne u;have na:a≠0:=half_ne u;have nb:b≠0:=pow_ne_zero _ (half_ne ω);have nt:t≠0:=pow_ne_zero _ (fne ω)
  have sq:a^2=z:=half_squared u
  rw [←sq];field_simp [na,nb,nt] <;>ring
theorem positive_pair (n:ℕ) {u ω:ℂ} (h:safe n u ω):rootPair n u ω=(-1:ℂ)^n*WeylRoot n u ω:=by
  cases n with
  | zero=>
    simp only [rootPair,Nat.cast_zero,zero_sub,neg_zero,pow_zero,one_mul]
    rw [show (-1:ℤ)= -((1:ℕ):ℤ) by norm_num,(nat_answer 1 u ω).2,(nat_answer 1 (-u) ω).2]
    have E:=endpoints 0 u ω;simp [tower,shift,mag,weight_neg] at E ⊢;linear_combination -E
  | succ n=>
    have a:(↑(n+1):ℤ)-1=(n:ℤ):=by omega
    have b: -(↑(n+1):ℤ)-1= -((n+2:ℕ):ℤ):=by omega
    rw [rootPair,a,b,(nat_answer n u ω).1,(nat_answer (n+2) (-u) ω).2,reverse_tower,sandwich]
    have nz:tower n u ω≠0:=tower_ne (safe_mono h (by omega))
    have e:=endpoints (n+1) u ω
    rw [Nat.cast_add_one] at e
    simp only [mul_inv,inv_pow,inv_neg,inv_one] at e ⊢
    calc
      _=((-1:ℂ)^(n+2))*(weight (u-ω*((n:ℂ)+1)))⁻¹*(weight (u+ω*((n:ℂ)+1)))⁻¹:=by
        have sign:(((-1:ℂ)^(n+2))⁻¹)=(-1:ℂ)^(n+2):=by rw [←inv_pow];simp
        simp only [sign]
        calc
          _=(tower n u ω*(tower n u ω)⁻¹)*(((-1:ℂ)^(n+2))*(weight (u-ω*((n:ℂ)+1)))⁻¹*(weight (u+ω*((n:ℂ)+1)))⁻¹):=by ring
          _=_:=by rw [mul_inv_cancel₀ nz,one_mul]
      _=((-1:ℂ)^(n+1))*WeylRoot (n+1) u ω:=by rw [mul_assoc, e];ring
theorem weyl_even (n:ℕ) (u ω:ℂ):WeylRoot n (-u) ω=WeylRoot n u ω:=by unfold WeylRoot;rw [f_neg,inv_inv];ring
theorem swap (m:ℤ) (u ω:ℂ):rootPair (-m) (-u) ω=rootPair m u ω:=by unfold rootPair;rw [neg_neg,neg_neg,mul_comm]
theorem signed_pair (m:ℤ) {u ω:ℂ} (h:safe m.natAbs u ω):rootPair m u ω=(-1:ℂ)^m.natAbs*WeylRoot m.natAbs u ω:=by
  by_cases hp:0≤m
  · have e:(m.natAbs:ℤ)=m:=by omega
    exact e ▸ positive_pair m.natAbs h
  · have e:(m.natAbs:ℤ)= -m:=by omega
    rw [←swap m u ω,←e,positive_pair _ (safe_neg h),weyl_even]
end AdS4CFT3.TwistedOmegaVector
#print axioms AdS4CFT3.TwistedOmegaVector.signed_pair
