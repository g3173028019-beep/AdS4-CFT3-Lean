import AdS4CFT3.ProtectedFractions
/-! Actual compact quarter-turns, not arbitrary sign assignments:
the AdS compact time/space rotors Ω and Γ₂Γ₄ act from the left, and a unit
sphere spin-plane quarter-turn acts from the right on odd matrices. -/
noncomputable section
namespace AdS4CFT3.CartanTurns
open FlavorCartans SuperchargeBasis BPSSquares Orthosymplectic AdSSymplectic
open GravitinoClifford InternalKillingBracket Matrix

def internal (k:ℕ) (a:A) : Internal (Label k 0) :=
  1+(basis k a).transpose*(plane-1)*basis k a

def eTurn (k:ℕ) (Q:Odd (Label k 0)) := asR omegaZ * Q
def jTurn (k:ℕ) (Q:Odd (Label k 0)) := asR angularZ * Q
def iTurn (k:ℕ) (a:A) (Q:Odd (Label k 0)) := Q*internal k a

private theorem cast_mul {I J K : Type*} [Fintype J] (X : Matrix I J ℤ) (Y : Matrix J K ℤ) :
    asR (X*Y)=asR X*asR Y := by ext i j;simp [asR,Matrix.mul_apply]
private theorem cast_zsmul {I J:Type*} (z:ℤ) (X:Matrix I J ℤ) : asR (z • X)=(z:ℝ) • asR X := by
  ext i j;simp [asR,zsmul_eq_mul,smul_eq_mul]

private theorem restrict (k:ℕ) (b a:A) : basis k b*internal k a=
    if b=a then plane*basis k b else basis k b := by
  rw [internal,Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc]
  by_cases h:b=a
  · subst b;rw [if_pos rfl,orthonormal,Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul];abel
  · rw [if_neg h,orthogonal _ _ _ h,Matrix.zero_mul,Matrix.zero_mul,add_zero]

private theorem table : ∀ b s r:Bool,
    omegaZ*localZ (b,s,r)=(-signZ s*signZ r) • localZ (b,s,!r) ∧
    angularZ*localZ (b,s,r)=(signZ b*signZ s*signZ r) • localZ (b,s,!r) ∧
    localZ (b,s,r)*planeZ=signZ r • localZ (b,s,!r) := by decide

theorem e_member (k:ℕ) (a:A) (b s r:Bool) : eTurn k (member k (a,b,s,r))=
    (-sig s*sig r) • member k (a,b,s,!r) := by
  have h:=congrArg asR (table b s r).1
  simp only [cast_mul,cast_zsmul,Int.cast_mul,Int.cast_neg] at h
  change asR omegaZ*(asR (localZ (b,s,r))*basis k a)=_
  rw [←Matrix.mul_assoc,h,Matrix.smul_mul];rfl

theorem j_member (k:ℕ) (a:A) (b s r:Bool) : jTurn k (member k (a,b,s,r))=
    (sig b*sig s*sig r) • member k (a,b,s,!r) := by
  have h:=congrArg asR (table b s r).2.1
  simp only [cast_mul,cast_zsmul,Int.cast_mul] at h
  change asR angularZ*(asR (localZ (b,s,r))*basis k a)=_
  rw [←Matrix.mul_assoc,h,Matrix.smul_mul];rfl

theorem i_member (k:ℕ) (a c:A) (b s r:Bool) : iTurn k c (member k (a,b,s,r))=
    if a=c then sig r • member k (a,b,s,!r) else member k (a,b,s,r) := by
  change (asR (localZ (b,s,r))*basis k a)*internal k c=_
  rw [Matrix.mul_assoc,restrict];split_ifs with h
  · have hh:=congrArg asR (table b s r).2.2;simp only [cast_mul,cast_zsmul] at hh
    rw [←Matrix.mul_assoc,show plane=asR planeZ by rfl,hh,Matrix.smul_mul];rfl
  · rfl

theorem e_smul (k:ℕ) (t:ℝ) (Q:Odd (Label k 0)) : eTurn k (t • Q)=t • eTurn k Q := Matrix.mul_smul _ _ _
theorem i_smul (k:ℕ) (a:A) (t:ℝ) (Q:Odd (Label k 0)) : iTurn k a (t • Q)=t • iTurn k a Q := Matrix.smul_mul _ _ _

@[simp] theorem e_neg (k:ℕ) (Q:Odd (Label k 0)) : eTurn k (-Q)= -eTurn k Q := Matrix.mul_neg _ _
@[simp] theorem i_neg (k:ℕ) (a:A) (Q:Odd (Label k 0)) : iTurn k a (-Q)= -iTurn k a Q := Matrix.neg_mul _ _

theorem i_half (k:ℕ) (a c:A) (b s r:Bool) :
    iTurn k c (iTurn k c (member k (a,b,s,r)))=(if a=c then (-1:ℝ) else 1) • member k (a,b,s,r) := by
  by_cases h:a=c
  · cases r <;> simp [i_member,i_smul,h,sig,signZ]
  · simp [i_member,h]

theorem ej_sign (k:ℕ) (a:A) (b s r:Bool) :
    eTurn k (jTurn k (member k (a,b,s,r)))=sig b • member k (a,b,s,r) := by
  cases b <;> cases s <;> cases r <;> simp [e_member,j_member,e_smul,sig,signZ]

theorem ei_sign (k:ℕ) (a:A) (b s r:Bool) :
    eTurn k (iTurn k a (member k (a,b,s,r)))=sig s • member k (a,b,s,r) := by
  cases s <;> cases r <;> simp [e_member,i_member,e_smul,sig,signZ]

end AdS4CFT3.CartanTurns
#print axioms AdS4CFT3.CartanTurns.ei_sign
