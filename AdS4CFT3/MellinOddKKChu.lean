import AdS4CFT3.MellinOddKKInverse
/-! # Finite Gamma transform for the odd bulk contact spectral decomposition

The relevant terminating Chu--Vandermonde identity is proved here by
taking successive genuine finite differences of a ratio of Gamma
functions. Applied to the quadratic left by the five bulk vertices,
the transformed polynomial factorizes at the physical twist t=p+2r. -/
namespace AdS4CFT3.MellinOddKKChu
open Real Finset MellinOddKKSource MellinOddKKThreshold MellinOddKKInverse
open scoped fwdDiff
noncomputable section
def seq (s A:ℝ)(i:ℕ):ℝ:=Gamma (s+i)/Gamma (A+i)
def fall : ℕ→ℝ→ℝ
  | 0,_=>1
  | r+1,z=>(z-r)*fall r z
theorem fall_left (r:ℕ)(z:ℝ):fall (r+1) z=z*fall r (z-1):=by
  induction r with
  | zero=>simp [fall]
  | succ r ih=>rw [fall,ih,fall];push_cast;ring
theorem fall_diag (r:ℕ)(q:ℝ):fall r (q+r-1)=rising r q:=by
  induction r with
  | zero=>simp [fall,rising]
  | succ r ih=>rw [fall_left,rising,Nat.cast_succ,show q+(r+1)-1=q+r by ring,ih]
theorem diff (s A:ℝ)(hs:0<s)(ha:0<A):fwdDiff (1:ℕ) (seq s A)=(s-A) • seq s (A+1):=by
  funext i;unfold fwdDiff seq;simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [show s+(i+1)=s+i+1 by ring,show A+(i+1)=A+i+1 by ring,show A+1+i=A+i+1 by ring,
    Gamma_add_one (by positivity:s+i≠0),Gamma_add_one (by positivity:A+i≠0)]
  field_simp [(Gamma_pos_of_pos (by positivity:0<A+i)).ne',show A+i≠0 by positivity] <;>ring
theorem iter (r:ℕ)(s A:ℝ)(hs:0<s)(ha:0<A):
    (fwdDiff (1:ℕ))^[r] (seq s A)=fall r (s-A) • seq s (A+r):=by
  induction r with
  | zero=>simp [fall]
  | succ r ih=>
    rw [Function.iterate_succ_apply',ih,fwdDiff_const_smul,diff _ _ hs (by positivity),
      smul_smul,fall,Nat.cast_succ,show A+(r+1)=A+r+1 by ring]
    congr 1;ring
theorem chu (r:ℕ)(s A:ℝ)(hs:0<s)(ha:0<A)(hq:0<s-A-r+1):
    (∑i∈range (r+1),(-1:ℝ)^(r-i)*(r.choose i:ℝ)*seq s A i)=
      Gamma s*Gamma (s-A+1)/(Gamma (A+r)*Gamma (s-A-r+1)):=by
  have u:=congrFun (iter r s A hs ha) 0
  rw [fwdDiff_iter_eq_sum_shift] at u
  simp only [nsmul_one,zero_add,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.mul_one] at u
  rw [u,seq,Nat.cast_zero,add_zero,add_zero]
  have d:=fall_diag r (s-A-r+1)
  rw [show s-A-r+1+r-1=s-A by ring] at d
  have q:=positive_shift hq r
  rw [show s-A-r+1+r=s-A+1 by ring] at q
  rw [d,q];field_simp [(Gamma_pos_of_pos hq).ne'] <;>ring
def A (p:ℝ):ℝ:=p/2+2
def B (p:ℝ):ℝ:=p+7/2
def a₀ (p:ℝ):ℝ:=(p-1)*(p+1)*(p+4)*(p+6)
def a₁ (p:ℝ):ℝ:=4*(p+3)*(p^2+6*p+1)
def a₂ (p:ℝ):ℝ:=4*(p+3)*(p+5)
def Q (p i:ℝ):ℝ:=a₀ p+a₁ p*i+a₂ p*i^2
theorem source_pol (p i:ℝ):polynomial p (i+2)=(i+2)*(i+1)*Q p i:=by
  unfold polynomial Q a₀ a₁ a₂;ring
def u₀ (p s:ℝ):ℝ:=a₀ p-a₁ p*s+a₂ p*s^2
def u₁ (p s:ℝ):ℝ:=a₁ p-a₂ p*(2*s+1)
def sum (r:ℕ)(s A:ℝ)(f:ℕ→ℝ):ℝ:=∑i∈range (r+1),(-1:ℝ)^(r-i)*(r.choose i:ℝ)*seq s A i*f i
theorem split (r:ℕ)(p s H:ℝ)(hs:0<s):
    sum r s H (fun i=>Q p i)=u₀ p s*sum r s H 1+u₁ p s*sum r (s+1) H 1+
      a₂ p*sum r (s+2) H 1:=by
  unfold sum;rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  simp only [Pi.one_apply,mul_one,seq]
  rw [show s+2+i=(s+i+1)+1 by ring,show s+1+i=(s+i)+1 by ring,
    Gamma_add_one (by positivity:s+i+1≠0),Gamma_add_one (by positivity:s+i≠0)]
  unfold Q u₀ u₁;ring
def val (r:ℕ)(s H:ℝ):ℝ:=Gamma s*Gamma (s-H+1)/(Gamma (H+r)*Gamma (s-H-r+1))
theorem base (r:ℕ)(s H:ℝ)(hs:0<s)(ha:0<H)(hq:0<s-H-r+1):sum r s H 1=val r s H:=by
  unfold sum val;simp only [Pi.one_apply,mul_one];exact chu r s H hs ha hq
theorem raise (r:ℕ)(s H:ℝ)(hs:0<s)(hq:0<s-H-r+1)(nt:s-H+1≠0):
    val r (s+1) H=val r s H*(s*(s-H+1)/(s-H-r+1)):=by
  unfold val
  rw [show s+1-H+1=(s-H+1)+1 by ring,show s+1-H-r+1=(s-H-r+1)+1 by ring,
    Gamma_add_one hs.ne',Gamma_add_one nt,Gamma_add_one hq.ne']
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem transformed (p:ℝ)(hp:1<p)(r:ℕ):
    sum r (B p+r-1) (A p) (fun i=>Q p i)=val r (B p+r-1) (A p)*a₀ (p+2*r):=by
  let s:=B p+r-1;let H:=A p
  have hr:=Nat.cast_nonneg (α:=ℝ) r
  have hs:0<s:=by dsimp [s,B];linarith
  have hH:0<H:=by dsimp [H,A];linarith
  have q:0<s-H-r+1:=by dsimp [s,H,A,B];linarith
  have q':0<s+1-H-r+1:=by linarith
  rw [split _ _ _ _ hs,base _ _ _ hs hH q,base _ _ _ (by linarith:0<s+1) hH q',
    base _ _ _ (by linarith:0<s+2) hH (by linarith)]
  change u₀ p s*val r s H+u₁ p s*val r (s+1) H+a₂ p*val r (s+2) H=_
  rw [show s+2=(s+1)+1 by ring,raise r (s+1) H (by linarith) q' (by linarith),raise r s H hs q (by linarith)]
  unfold u₀ u₁ a₀ a₁ a₂
  rw [show s-H-r+1=(p+3)/2 by dsimp [s,H,A,B];ring,
    show s+1-H-r+1=(p+5)/2 by dsimp [s,H,A,B];ring]
  dsimp only [s,H,A,B];generalize val r (p+7/2+r-1) (p/2+2)=v
  field_simp [show p+3≠0 by linarith,show p+5≠0 by linarith] <;>ring
#print axioms transformed
end
end AdS4CFT3.MellinOddKKChu
