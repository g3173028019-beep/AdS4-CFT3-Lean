import AdS4CFT3.MellinOddGravityJetCrossing
/-! # Finite SL(2) inverse, crossing parity, and the all-spin threshold projector

The projection is proved inverse to every leading collinear block,
and intertwines the true reflected Barnes contour with (-1)^J. Thus
even spins add and odd spins cancel before any numerical evaluation. -/
namespace AdS4CFT3.MellinOddGravityCollinear
open Finset
open MellinOddGravityJetQ (R Q)
open MellinOddGravityThresholdU (anti inv BQ addR rp)
open MellinEvenKKR4Sum (f)
open MellinOddGravityJetCrossing (w act)
noncomputable section
theorem triangle {K:Type*}[AddCommMonoid K](F:ℕ→ℕ→K)(l:ℕ):
    (∑n∈range (l+1),∑k∈range (n+1),F n k)=
    ∑k∈range (l+1),∑i∈range (l-k+1),F (k+i) k:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [sum_range_succ,ih]
    symm
    calc
      _=(∑k∈range (l+1),((∑i∈range (l-k+1),F (k+i) k)+F (l+1) k))+F (l+1) (l+1):=by
        rw [sum_range_succ];congr 1
        · apply sum_congr rfl;intro k hk
          rw [show l+1-k+1=(l-k+1)+1 by have :=mem_range.mp hk;omega,sum_range_succ,
            show k+(l-k+1)=l+1 by have :=mem_range.mp hk;omega]
        · simp
      _=_:=by rw [sum_add_distrib,sum_range_succ (fun k=>F (l+1) k) (l+1)];ac_rfl
theorem sign (m i:ℕ)(h:i≤m):(-1:ℚ)^(m-i)=(-1:ℚ)^m*(-1)^i:=MellinOddGravityThresholdU.sgn _ _ h
theorem mirrored (a:ℚ)(m:ℕ):R m (1-a-m)=(-1)^m*R m a:=by
  induction m with
  | zero=>simp [R]
  | succ m ih=>
    rw [MellinOddGravityThresholdU.oneR,R,pow_succ];push_cast
    rw [show 1-a-(m+1)+1=1-a-m by ring,ih];ring
def kernel (a:ℚ)(k n:ℕ):ℚ:=R (n-k) (a+k)^2/(f (n-k)*R (n-k) (2*(a+k)))
theorem term {a:ℚ}(ha:1≤a)(k m i:ℕ)(hi:i≤m):
    anti a (k+m) (k+i)*(R i (a+k)/f i)=
      anti a (k+m) k*((-1:ℚ)^i*(m.choose i:ℚ)*R i (2*(a+k)+m-1)/R i (a+k)):=by
  let A:=a+k;let D:=2*A+m-1
  have hA:0<A:=by dsimp [A];linarith [Nat.cast_nonneg (α:=ℚ) k]
  have hD:0<D:=by dsimp [D,A];linarith [Nat.cast_nonneg (α:=ℚ) k,Nat.cast_nonneg (α:=ℚ) m]
  have p:=addR A i (m-i);rw [Nat.add_sub_of_le hi] at p
  have q:=addR D i (m-i);rw [Nat.add_sub_of_le hi] at q
  unfold anti;rw [show k+m-(k+i)=m-i by omega,show k+m-k=m by omega,
    sign _ _ hi,Nat.cast_choose ℚ hi];push_cast
  rw [show a+(k+i)=A+i by dsimp [A];ring,show 2*a+(k+m)+(k+i)-1=D+i by dsimp [D,A];ring,
    show 2*a+(k+m)+k-1=D by dsimp [D,A];ring]
  change _=(-1:ℚ)^m*R m A^2/(f m*R m D)*((-1)^i*((m.factorial:ℚ)/((i.factorial:ℚ)*(m-i).factorial))*R i D/R i A)
  rw [p,q,show (m.factorial:ℚ)=f m by rfl,show (i.factorial:ℚ)=f i by rfl,show ((m-i).factorial:ℚ)=f (m-i) by rfl]
  field_simp [(MellinEvenKKR4Sum.fp _).ne',(rp hA i).ne',(rp hD i).ne',
    (rp (show 0<D+i by positivity) (m-i)).ne'] <;>ring
theorem cross_inner {a:ℚ}(ha:1≤a)(k m:ℕ):
    (∑i∈range (m+1),anti a (k+m) (k+i)*w a (k+i) k)=(-1:ℚ)^(k+m)*anti a (k+m) k:=by
  let A:=a+k;let D:=2*A+m-1
  have hA:0<A:=by dsimp [A];linarith [Nat.cast_nonneg (α:=ℚ) k]
  have z:=MellinOddGravityPfaff.chu D (MellinOddGravityPfaff.pos hA) m
  simp only [MellinOddGravityPfaff.rQ] at z
  have v (i:ℕ)(hi:i∈range (m+1)):anti a (k+m) (k+i)*w a (k+i) k=
      ((-1:ℚ)^k*anti a (k+m) k)*((-1:ℚ)^i*(m.choose i:ℚ)*R i D/R i A):=by
    unfold w;rw [show k+i-k=i by omega];change _=_*_
    linear_combination (-1:ℚ)^k*term ha k m i (by have :=mem_range.mp hi;omega)
  rw [sum_congr rfl v,←mul_sum,z,show A-D=1-A-m by dsimp [D];ring,mirrored]
  field_simp [(rp hA _).ne'];rw [pow_add];ring
theorem parity {a:ℚ}(ha:1≤a)(v:ℕ→ℚ)(l:ℕ):
    inv a (act a v) l=(-1:ℚ)^l*inv a v l:=by
  unfold inv act;simp only [mul_sum];rw [triangle (fun n k=>anti a l n*(w a n k*v k))]
  apply sum_congr rfl;intro k hk;have le:k≤l:=by have :=mem_range.mp hk;omega
  have h:=cross_inner ha k (l-k);rw [Nat.add_sub_of_le le] at h
  simp only [←mul_assoc,←sum_mul,h]
theorem inverse_inner {a:ℚ}(ha:1≤a)(k m:ℕ):
    (∑i∈range (m+1),anti a (k+m) (k+i)*kernel a k (k+i))=if m=0 then 1 else 0:=by
  let A:=a+k;let D:=2*A+m-1
  have hA:0<A:=by dsimp [A];linarith [Nat.cast_nonneg (α:=ℚ) k]
  have z:=MellinOddGravityPfaff.chu D (MellinOddGravityPfaff.pos (show 0<2*A by positivity)) m
  simp only [MellinOddGravityPfaff.rQ] at z
  have v (i:ℕ)(hi:i∈range (m+1)):anti a (k+m) (k+i)*kernel a k (k+i)=
      anti a (k+m) k*((-1:ℚ)^i*(m.choose i:ℚ)*R i D/R i (2*A)):=by
    unfold kernel;rw [show k+i-k=i by omega]
    have q:=term ha k m i (by have :=mem_range.mp hi;omega)
    change _=anti a (k+m) k*((-1:ℚ)^i*(m.choose i:ℚ)*R i D/R i (2*A))
    change anti a (k+m) (k+i)*(R i A/f i)=anti a (k+m) k*_ at q
    calc
      _=(anti a (k+m) (k+i)*(R i A/f i))*(R i A/R i (2*A)):=by dsimp only [A];simp only [div_eq_mul_inv,mul_inv_rev];ring
      _=_:=by rw [q];change anti a (k+m) k*((-1:ℚ)^i*(m.choose i:ℚ)*R i D/R i A)*(R i A/R i (2*A))=_
              field_simp [(rp hA i).ne',(rp (show 0<2*A by positivity) i).ne'] <;>ring
  rw [sum_congr rfl v,←mul_sum,z,show 2*A-D=1-0-m by dsimp [D];ring,mirrored];cases m with
  | zero=>simp [anti,R,f]
  | succ m=>simp [MellinOddGravityThresholdU.oneR]
def expand (a:ℚ)(v:ℕ→ℚ)(n:ℕ):ℚ:=∑k∈range (n+1),v k*kernel a k n
theorem inverse {a:ℚ}(ha:1≤a)(v:ℕ→ℚ)(l:ℕ):inv a (expand a v) l=v l:=by
  unfold inv expand;simp only [mul_sum];rw [triangle (fun n k=>anti a l n*(v k*kernel a k n))]
  have v' (k:ℕ)(hk:k∈range (l+1)):(∑i∈range (l-k+1),anti a l (k+i)*(v k*kernel a k (k+i)))=
      if k=l then v l else 0:=by
    have le:k≤l:=by have :=mem_range.mp hk;omega
    have e:=inverse_inner ha k (l-k);rw [Nat.add_sub_of_le le] at e
    calc _=v k*∑i∈range (l-k+1),anti a l (k+i)*kernel a k (k+i):=by rw [mul_sum];apply sum_congr rfl;intro;intro;ring
         _=_:=by rw [e];by_cases kl:k=l <;>simp [kl,show l-k=0 ↔ k=l by omega]
  rw [sum_congr rfl v'];simp
theorem projected (b l:ℕ):inv (MellinOddGravityJetQ.aQ b) (Q b 0) l=
    ((1+(-1:ℚ)^l)/2)*((-1:ℚ)^l*R l (MellinOddGravityJetQ.aQ b)/(4^l*R l (BQ b+1))):=by
  have h:1≤MellinOddGravityJetQ.aQ b:=by unfold MellinOddGravityJetQ.aQ;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have e:=parity h (MellinOddGravityThresholdU.side false b) l
  rw [show act _ _=MellinOddGravityThresholdU.side true b by funext n;exact (MellinOddGravityJetCrossing.crossing b n).symm] at e
  simp_rw [inv,MellinOddGravityThresholdU.both,mul_div_assoc'] 
  simp only [mul_add];rw [←sum_div,sum_add_distrib]
  delta inv at e
  have q:=MellinOddGravityThresholdU.simple b l;unfold inv at q
  linear_combination e/2+((1+(-1:ℚ)^l)/2)*q
#print axioms projected
#print axioms inverse
end
end AdS4CFT3.MellinOddGravityCollinear
