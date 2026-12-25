import AdS4CFT3.M2FiniteCenter
/-! # Checked twisted cyclicity for closed color traces at every finite rank
The microscopic mirror covariance is directional before color summation.
The right Bopp action derives the single-leg Boltzmann twist; a closed gauge
cycle loses the chemical-potential factor but retains the physical parity sign. -/
namespace AdS4CFT3.M2GaugeKMS
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter MvPolynomial Finset
open MesonPolarization (Spinor skew)
open scoped BigOperators
variable {N:ℕ}
def ch (z:Config N) (i j:Fin N):ℝ:=2*Real.pi*(z i-z j)
def ratio (z:Config N) (f:Field N):ℝ:=Real.exp (-(ch z f.i f.j))
lemma forward_balance (z:Config N) (a b:Field N):edge z b a= -ratio z a*edge z a b:=by
  by_cases h:(b.i,b.j)=(a.j,a.i)
  · have h₁:b.i=a.j:=congrArg Prod.fst h
    have h₂:b.j=a.i:=congrArg Prod.snd h
    simp only [edge,h₁,h₂,if_true,ratio,K,ch,M2RankTwoMoments.H]
    have sym:skew b.p a.p= -skew a.p b.p:=by unfold skew;ring
    have he(x:ℝ):1+Real.tanh x=Real.exp x/Real.cosh x:=by
      rw [Real.tanh_eq_sinh_div_cosh];field_simp [(Real.cosh_pos x).ne'];rw [Real.cosh_eq,Real.sinh_eq];ring
    rw [sym,he,he,show Real.pi*(z a.j-z a.i)= -(Real.pi*(z a.i-z a.j)) by ring,Real.cosh_neg,
        show -(2*Real.pi*(z a.i-z a.j))= -(Real.pi*(z a.i-z a.j))-(Real.pi*(z a.i-z a.j)) by ring,Real.exp_sub]
    field_simp [Real.exp_ne_zero,(Real.cosh_pos _).ne']
  · have h':(a.i,a.j)≠(b.j,b.i):=fun t=>h (Prod.ext (congrArg Prod.snd t).symm (congrArg Prod.fst t).symm)
    simp [edge,h,h']
def right (z:Config N) (f:Field N):Op N:=left z f-(ratio z f+1) • D z f
lemma d_comm (z:Config N) (a b:Field N):br (D z a) (left z b)=edge z a b • (1:Op N):=by
  apply LinearMap.ext;intro u
  simp [br_eq,Module.End.mul_apply,D_left,Algebra.smul_def,algebraMap_eq]
lemma right_comm (z:Config N) (a b:Field N):Commute (right z a) (left z b):=by
  apply sub_eq_zero.mp
  rw [right,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  have h:=elementary z a b;rw [←gap_cancels z a b,forward_balance z a b] at h
  have dh:=d_comm z a b;rw [br_eq] at dh
  have h₀:edge z a b- -ratio z a*edge z a b=(ratio z a+1)*edge z a b:=by ring
  rw [h₀,←smul_smul] at h
  rw [show left z a*left z b-(ratio z a+1) • (D z a*left z b)-
      (left z b*left z a-(ratio z a+1) • (left z b*D z a))=
      (left z a*left z b-left z b*left z a)-(ratio z a+1) • (D z a*left z b-left z b*D z a) by rw [smul_sub];abel,
    dh,h,sub_self]
def LA (z:Config N):Subalgebra ℝ (Op N):=Algebra.adjoin ℝ (Set.range (left z))
lemma left_mem (z:Config N) (f:Field N):left z f∈LA z:=Algebra.subset_adjoin (Set.mem_range_self _)
lemma LA_comm (z:Config N) (f:Field N) {A:Op N} (h:A∈LA z):Commute (right z f) A:=by
  induction h using Algebra.adjoin_induction with
  | mem y hy=>obtain ⟨b,rfl⟩:=hy;exact right_comm z f b
  | algebraMap r=>exact (Algebra.commutes r _).symm
  | add u v _ _ hu hv=>exact hu.add_right hv
  | mul u v _ _ hu hv=>exact hu.mul_right hv
lemma right_unit (z:Config N) (f:Field N):right z f 1=left z f 1:=by simp [right,D_apply]
lemma vacuum_ratio (z:Config N) (f:Field N) (A:Op N):
    vacuum (right z f*A)= -ratio z f*vacuum (left z f*A):=by
  let E:S N→ₐ[ℝ]ℝ:=aeval (fun _=>0)
  change E (right z f (A 1))= -ratio z f*E (left z f (A 1))
  have h:E (Q f)=0:=by simp [E,Q]
  simp only [right,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,left_apply,map_add,map_mul,
    h,zero_mul,zero_add,smul_eq_mul];ring
def Test (z:Config N) (t:ℝ) (A:Op N):Prop:=A∈LA z ∧ ∀B∈LA z,vacuum (A*B)=t*vacuum (B*A)
theorem single (z:Config N) (a:Field N):Test z (-(Real.exp (ch z a.i a.j))) (left z a):=by
  refine ⟨left_mem z a,?_⟩;intro B hB
  have he:vacuum (B*left z a)=vacuum (right z a*B):=by
    rw [(LA_comm z a hB).eq];change aeval (fun _:Slot N=>(0:ℝ)) (B (left z a 1))=
      aeval (fun _:Slot N=>(0:ℝ)) (B (right z a 1));rw [right_unit]
  rw [he,vacuum_ratio,ratio,Real.exp_neg]
  field_simp [Real.exp_ne_zero]
lemma tzero (z:Config N) (t:ℝ):Test z t 0:=⟨(LA z).zero_mem,by simp⟩
lemma tone (z:Config N):Test z 1 1:=⟨(LA z).one_mem,by simp⟩
lemma tadd {z:Config N} {t:ℝ} {A B:Op N} (ha:Test z t A) (hb:Test z t B):Test z t (A+B):=by
  refine ⟨(LA z).add_mem ha.1 hb.1,?_⟩;intro C hC
  simp only [add_mul,mul_add,map_add,ha.2 _ hC,hb.2 _ hC]
lemma tsmul {z:Config N} {t:ℝ} {A:Op N} (ha:Test z t A) (s:ℝ):Test z t (s • A):=by
  refine ⟨(LA z).smul_mem ha.1 _,?_⟩;intro C hC
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,ha.2 _ hC];ring
lemma tneg {z:Config N} {t:ℝ} {A:Op N} (ha:Test z t A):Test z t (-A):=by
  have hn:(-1:ℝ) • A= -A:=neg_one_smul ℝ A
  exact hn ▸ tsmul ha (-1:ℝ)
lemma tmul {z:Config N} {s t:ℝ} {A B:Op N} (ha:Test z s A) (hb:Test z t B):Test z (s*t) (A*B):=by
  refine ⟨(LA z).mul_mem ha.1 hb.1,?_⟩;intro C hC
  rw [mul_assoc,ha.2 _ ((LA z).mul_mem hb.1 hC),mul_assoc B C A,hb.2 _ ((LA z).mul_mem hC ha.1),mul_assoc C A B,mul_assoc]
lemma tsum {ι:Type*} {z:Config N} {t:ℝ} (s:Finset ι) (f:ι→Op N) (hf:∀i∈s,Test z t (f i)):
    Test z t (∑i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [tzero]
  | insert i s hi ih=>rw [sum_insert hi];exact tadd (hf i (by simp)) (ih (fun a ha=>hf a (by simp [ha])))
def wtC (z:Config N) (k:ℕ) (i j:Fin N):ℝ:=(-1:ℝ)^k*Real.exp (ch z i j)
lemma wt_diag (z:Config N) (k:ℕ) (i:Fin N):wtC z k i i=(-1:ℝ)^k:=by simp [wtC,ch]
lemma wt_mul (z:Config N) (k l:ℕ) (i j b:Fin N):wtC z k i j*wtC z l j b=wtC z (k+l) i b:=by
  unfold wtC;rw [pow_add,show ch z i b=ch z i j+ch z j b by unfold ch;ring,Real.exp_add];ring
lemma matrix_pow {z:Config N} (A:Mat N (Op N)) (ha:∀i j,Test z (wtC z 1 i j) (A i j)) (k:ℕ) (i j:Fin N):
    Test z (wtC z k i j) ((A^k) i j):=by
  induction k generalizing i j with
  | zero=>rw [pow_zero,Matrix.one_apply];split_ifs with he
          · subst j;rw [wt_diag,pow_zero];exact tone _
          · exact tzero _ _
  | succ k ih=>rw [pow_succ,Matrix.mul_apply];apply tsum;intro a _
               rw [←wt_mul z k 1 i a j];exact tmul (ih i a) (ha a j)
theorem closed_trace {z:Config N} (A:Mat N (Op N)) (ha:∀i j,Test z (wtC z 1 i j) (A i j)) (k:ℕ):
    Test z ((-1:ℝ)^k) ((A^k).trace):=by
  apply tsum;intro i _;rw [←wt_diag z k i];exact matrix_pow A ha k i i
lemma raw_entry (z:Config N) (p:Spinor) (i j:Fin N):Test z (wtC z 1 i j) (mat z p i j):=by
  simpa [wtC,field,M,mat] using single z (field p (i,j))
def rmat (z:Config N) (p:Spinor):Mat N (Op N):=fun i j=>remF (left z) (field p (i,j))
lemma rel_entry [NeZero N] (z:Config N) (p:Spinor) (i j:Fin N):
    Test z (wtC z 1 i j) (rmat z p i j):=by
  have hh:=closed_trace (mat z p) (raw_entry z p) 1
  simp only [pow_one] at hh
  unfold rmat;rw [relative_mask]
  by_cases he:i=j
  · subst j;rw [if_pos (show (field p (i,i)).i=(field p (i,i)).j from rfl),sub_eq_add_neg]
    apply tadd (raw_entry z p i i);rw [wt_diag,pow_one];exact tneg (tsmul hh _)
  · rw [if_neg (show (field p (i,j)).i≠(field p (i,j)).j from he),sub_zero]
    exact raw_entry ..
theorem gauge_cycle [NeZero N] (z:Config N) (p:Spinor) (k:ℕ) {B:Op N} (hb:B∈LA z):
    vacuum ((rmat z p^k).trace*B)=(-1:ℝ)^k*vacuum (B*(rmat z p^k).trace):=
  (closed_trace _ (rel_entry z p) k).2 B hb
#print axioms single
#print axioms closed_trace
#print axioms gauge_cycle
end
end AdS4CFT3.M2GaugeKMS

