import AdS4CFT3.RankOneFockCharacter
import AdS4CFT3.RankOneTwistedABJM
import AdS4CFT3.TwistedOmegaVector
/-! Signed ABJM monopole zero lines and their Ramond vacuum. The
polarization can be chosen separately on each line. The exact integer
vacuum charge absorbs both the four half-holonomies and every change
of chamber; the phase/sign is kept, never chosen after projection. -/
noncomputable section
namespace AdS4CFT3.AbelianZeroLines
open Complex Filter RankOneBF RankOneBFMolien RankOneTwistedABJM TwistedCircleProduct TwistedChiralFactor
open TwistedABJMMatter TwistedOmegaSpectrum TwistedOmegaPochhammer DiscreteFock
open scoped BigOperators Topology

def rho :Fl→ℤ:=![1,1,-1,-1]
def idx (d:ℤ) (n:Fl→ℤ) (i:Fl):ℤ:=exponent (rho i*d) (n i)
abbrev Mode (d:ℤ) (n:Fl→ℤ):=Σi:Fl,Fin (idx d n i).natAbs
def ferm {d:ℤ} {n:Fl→ℤ} (u:Mode d n):Bool:=decide (idx d n u.1<0)
def sgn (b:Bool):ℤ:=if b then -1 else 1
def qline {d:ℤ} {n:Fl→ℤ} (B:Mode d n→Bool) (u:Mode d n):ℤ:=sgn (B u)*rho u.1
def orient (b:Bool) (x:ℂ):ℂ:=if b then -x else x
def base {d:ℤ} {n:Fl→ℤ} (a:Fl→ℂ) (v ω:ℂ) (u:Mode d n):ℂ:=
    (rho u.1:ℂ)*v+a u.1+ω*(mag _ u.2:ℂ)
def energy {d:ℤ} {n:Fl→ℤ} (a:Fl→ℂ) (v ω:ℂ) (B:Mode d n→Bool) (u:Mode d n):ℂ:=
    fugacity (orient (B u) (base a v ω u))
def shiftCharge (d:ℤ) (n:Fl→ℤ) (B:Mode d n→Bool):ℤ:=
    2*d+1-n 0-n 1-∑u:Mode d n,if B u then rho u.1*sgn (ferm u) else 0
def pref {d:ℤ} {n:Fl→ℤ} (a:Fl→ℂ) (v ω:ℂ) (B:Mode d n→Bool):ℂ:=
    ∏u:Mode d n,((sgn (B u):ℂ)*half (orient (B u) (base a v ω u)))^(sgn (ferm u))
theorem has_mode {d:ℤ} {n:Fl→ℤ} (u:Mode d n):idx d n u.1≠0:=by
  intro z;have l:0<(idx d n u.1).natAbs:=Nat.zero_lt_of_lt u.2.isLt;rw [z] at l;exact Nat.lt_irrefl 0 l
theorem sgn_ferm {d:ℤ} {n:Fl→ℤ} (u:Mode d n):sgn (ferm u)=(idx d n u.1).sign:=by
  by_cases h:idx d n u.1<0
  · simp [ferm,sgn,h,Int.sign_eq_neg_one_of_neg h]
  · simp [ferm,sgn,h,Int.sign_eq_one_of_pos (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (has_mode u)))]
theorem sign_mag (p:ℤ):p.sign*(p.natAbs:ℤ)=p:=by
  rcases lt_trichotomy p 0 with h|h|h
  · rw [Int.sign_eq_neg_one_of_neg h];omega
  · subst p;rfl
  · rw [Int.sign_eq_one_of_pos h];omega
theorem raw_charge (d:ℤ) {n:Fl→ℤ} (tw:twist n):
    (∑u:Mode d n,rho u.1*sgn (ferm u))=2*(2*d+1-n 0-n 1):=by
  simp_rw [sgn_ferm];rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e (i:Fl):((idx d n i).natAbs:ℤ)*(rho i*(idx d n i).sign)=rho i*idx d n i:=by
    rw [show ∀a b c:ℤ,a*(b*c)=b*(c*a) by intros;ring,sign_mag]
  simp_rw [e];simp [Fin.sum_univ_succ,rho,idx,exponent];unfold twist at tw;omega
theorem vacuum_charge (d:ℤ) {n:Fl→ℤ} (tw:twist n) (B:Mode d n→Bool):
    (∑u:Mode d n,qline B u*sgn (ferm u))=2*shiftCharge d n B:=by
  have h (u:Mode d n):qline B u*sgn (ferm u)=rho u.1*sgn (ferm u)-2*(if B u then rho u.1*sgn (ferm u) else 0):=by
    cases e:B u <;>cases w:ferm u <;>simp [qline,e,w,sgn] <;>ring
  simp_rw [h];rw [Finset.sum_sub_distrib,←Finset.mul_sum,raw_charge d tw];unfold shiftCharge;ring

theorem all_modes (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (v ω:ℂ):
    four d n a v ω=∏u:Mode d n,weight (base a v ω u)^sgn (ferm u):=by
  calc
    four d n a v ω=∏i:Fl,answer (idx d n i) ((rho i:ℂ)*v+a i) ω:=by simp [Fin.prod_univ_succ,four,idx,rho,mul_assoc]
    _=_:=by simp_rw [sgn_ferm];rw [Fintype.prod_sigma];rfl
theorem reflect (b:Bool) (x y:ℂ) (q:ℤ):
    weight (x+y*q)=(sgn b:ℂ)*weight (orient b x+y*((sgn b*q:ℤ):ℂ)):=by
  cases b with
  | false=>simp [sgn,orient]
  | true=>
    simp only [sgn,if_true,orient,neg_one_mul,Complex.ofReal_neg,Int.cast_neg,Int.cast_one]
    rw [show -x+y*-(q:ℂ)= -(x+y*q) by ring,TwistedOmegaVector.weight_neg];ring
theorem line_factor (b f:Bool) (x y:ℂ) (q:ℤ):
    weight (x+y*q)^sgn f=
      ((sgn b:ℂ)*half (orient b x))^sgn f*(half y)^(sgn b*q*sgn f)*
      single f (fugacity (orient b x)*(fugacity y)^(sgn b*q)):=by
  rw [reflect b x y q,weight,half_add,half_zsmul,f_add,fug_zsmul,zpow_mul (half y) (sgn b*q) (sgn f)]
  cases b <;>cases f <;>simp [sgn,single,div_eq_mul_inv,mul_inv,inv_inv,mul_comm,mul_left_comm,mul_assoc] <;>ring

theorem factorization (d:ℤ) {n:Fl→ℤ} (tw:twist n) (a:Fl→ℂ) (v ω y:ℂ) (B:Mode d n→Bool):
    four d n a (v+y) ω=pref a v ω B*character ferm (energy a v ω B) (qline B) (shiftCharge d n B) (fugacity y):=by
  rw [all_modes]
  have E (u:Mode d n):base a (v+y) ω u=base a v ω u+y*(rho u.1:ℂ):=by unfold base;ring
  have L (u:Mode d n):weight (base a (v+y) ω u)^sgn (ferm u)=
      ((sgn (B u):ℂ)*half (orient (B u) (base a v ω u)))^sgn (ferm u)*(half y)^(sgn (B u)*rho u.1*sgn (ferm u))*
      single (ferm u) (fugacity (orient (B u) (base a v ω u))*(fugacity y)^(sgn (B u)*rho u.1)):=by rw [E,line_factor (B u)]
  simp_rw [L,Finset.prod_mul_distrib]
  have H: (half y)^(∑u:Mode d n,sgn (B u)*rho u.1*sgn (ferm u))=(fugacity y)^shiftCharge d n B:=by
    change (half y)^(∑u:Mode d n,qline B u*sgn (ferm u))=_
    rw [vacuum_charge d tw B,zpow_mul];congr 1;exact half_squared y
  simp only [mul_assoc] at H
  simp only [zproduct _ _ (half_ne y),H,pref,character,qline,energy,mul_assoc]
end AdS4CFT3.AbelianZeroLines
#print axioms AdS4CFT3.AbelianZeroLines.vacuum_charge
#print axioms AdS4CFT3.AbelianZeroLines.factorization
