import AdS4CFT3.MellinEvenKKSupport
/-! # Symbolic, charge-dependent normalization of the surviving measurements

Factor out C_b=(b!)^4/(2b+1)! from the actual Gamma integrals, with
b=p/2−1. The remaining finite projection is a rational function of b,
so the two low-spin entries may be evaluated for every charge at once. -/
namespace AdS4CFT3.MellinEvenKKReduced
open Finset MellinProjection MellinEvenKKOrthogonal
noncomputable section
def rise (x:ℚ):ℕ→ℚ
 | 0=>1
 | n+1=>(x+n)*rise x n
def baseline (b:ℕ):ℚ:=F b^4/F (2*b+1)
theorem baseline_pos (b:ℕ):0<baseline b:=by unfold baseline F;positivity
theorem fact (a n:ℕ):rise ((a:ℚ)+1) n=F (a+n)/F a:=by
  induction n with
  | zero=>simp [rise,nz]
  | succ n ih=>
    have s (k:ℕ):F (k+1)=((k:ℚ)+1)*F k:=by unfold F;rw [Nat.factorial_succ];push_cast;ring
    rw [rise,ih,show a+(n+1)=(a+n)+1 by omega,s];push_cast;ring
def summand (x:ℚ)(m n r:ℕ):ℚ:=(-1)^r*rise (x+1) m^2*rise (2*x+1) (m+r)*rise (x+1) (n+r)*rise (x+1) n/
  (F r*F (m-r)*rise (2*x+1) (2*m)*rise (x+1) r*rise (2*x+2) (n+r))
def R (x:ℚ)(m n:ℕ):=∑r∈range (m+1),summand x m n r
theorem term (b m n r:ℕ)(hr:r≤m):
    anti (b+m) (m-r)*(-1)^r/F r*moment b n r=baseline b*summand b m n r:=by
  rw [anti,chooseQ (show m-r≤b+m by omega),chooseQ (show m-r≤2*(b+m) by omega)]
  unfold baseline summand moment
  rw [show 2*(b:ℚ)+1=((2*b:ℕ):ℚ)+1 by push_cast;ring,
    show 2*(b:ℚ)+2=((2*b+1:ℕ):ℚ)+1 by push_cast;ring]
  simp only [fact]
  rw [show b+m-(m-r)=b+r by omega,show 2*(b+m)-(m-r)=2*b+m+r by omega,
    show 2*b+(m+r)=2*b+m+r by omega,show b+(n+r)=b+n+r by omega,
    show 2*b+2*m=2*(b+m) by omega,show 2*b+1+(n+r)=2*b+n+r+1 by omega]
  field_simp [nz] <;>ring
theorem normalized (b m n:ℕ):projected b m n=baseline b*R b m n:=by
  rw [projected,R,mul_sum];apply sum_congr rfl;intro r hr;exact term b m n r (by have :=mem_range.mp hr;omega)
end
end AdS4CFT3.MellinEvenKKReduced
