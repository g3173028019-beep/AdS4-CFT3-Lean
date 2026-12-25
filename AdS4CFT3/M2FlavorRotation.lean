import AdS4CFT3.M2GaugeKMS
/-! # Exact flavor quarter-turn of the finite-rank microscopic oscillator -/
namespace AdS4CFT3.M2FlavorRotation
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2GaugeKMS MvPolynomial Finset
open MesonPolarization (Spinor)
open scoped BigOperators
variable {N:ℕ}
def rot (p:Spinor):Spinor:=(-p.2,p.1)
def rf (f:Field N):Field N:={f with p:=rot f.p}
def rv (v:Slot N):S N:=if v.2=0 then X (v.1,1) else -X (v.1,0)
def R:S N→ₐ[ℝ]S N:=aeval rv
lemma RX (v:Slot N):R (X v)=rv v:=aeval_X _ _
lemma zeroR (u:S N):constantCoeff (R u)=constantCoeff u:=by
  induction u using MvPolynomial.induction_on with
  | C r=>simp [R]
  | add f g hf hg=>simp [hf,hg]
  | mul_X f v hf=>simp [map_mul,RX,rv,apply_ite]
lemma rq (f:Field N):R (Q f)=Q (rf f):=by
  simp [rf,rot,Q,R,rv];ring
lemma pd_slot (z:Config N) (f:Field N) (a:Slot N):
    R (D z f (X a))=D z (rf f) (R (X a)):=by
  obtain ⟨c,i⟩:=a;fin_cases i <;>by_cases hc:c=(f.j,f.i) <;>
    simp [RX,rv,D_apply,px,rf,rot,K,hc,apply_ite,R] <;>ring
lemma RD (z:Config N) (f:Field N) (u:S N):R (D z f u)=D z (rf f) (R u):=by
  induction u using MvPolynomial.induction_on with
  | C r=>simp [R,D_apply]
  | add u v hu hv=>simp [map_add,hu,hv]
  | mul_X u v hu=>simp only [leib,map_add,map_mul,hu,pd_slot]
def Linked (A B:Op N):Prop:=∀u:S N,R (A u)=B (R u)
lemma link_field (z:Config N) (f:Field N):Linked (left z f) (left z (rf f)):=by
  intro u;rw [left_apply,left_apply,map_add,map_mul,rq,RD]
lemma lzero:Linked (0:Op N) 0:=fun _=>map_zero _
lemma lone:Linked (1:Op N) 1:=fun _=>rfl
lemma ladd {A B C D:Op N} (h:Linked A B) (j:Linked C D):Linked (A+C) (B+D):=by
  intro u;rw [LinearMap.add_apply,map_add,h,j];rfl
lemma lsub {A B C D:Op N} (h:Linked A B) (j:Linked C D):Linked (A-C) (B-D):=by
  intro u;rw [LinearMap.sub_apply,map_sub,h,j];rfl
lemma lsmul (s:ℝ) {A B:Op N} (h:Linked A B):Linked (s • A) (s • B):=by
  intro u;rw [LinearMap.smul_apply,map_smul,h];rfl
lemma lneg {A B:Op N} (h:Linked A B):Linked (-A) (-B):=by
  intro u;rw [LinearMap.neg_apply,map_neg,h];rfl
lemma lmul {A B C D:Op N} (h:Linked A B) (j:Linked C D):Linked (A*C) (B*D):=by
  intro u;rw [Module.End.mul_apply,Module.End.mul_apply,h,j]
lemma lsum {ι:Type*} (T:Finset ι) (f g:ι→Op N) (he:∀i∈T,Linked (f i) (g i)):
    Linked (∑i∈T,f i) (∑i∈T,g i):=by
  classical
  induction T using Finset.induction_on with
  | empty=>simp [lzero]
  | insert i s hi ih=>rw [sum_insert hi,sum_insert hi];exact ladd (he i (by simp)) (ih (fun j hj=>he j (by simp [hj])))
lemma lvac {A B:Op N} (h:Linked A B):vacuum A=vacuum B:=by
  have hh:=h 1;rw [show R (1:S N)=1 from map_one R] at hh
  simp only [vacuum,LinearMap.comp_apply,AlgHom.toLinearMap_apply,atOne,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.aeval_zero']
  rw [←hh,zeroR]
lemma lM (z:Config N) (p:Spinor) (c:Color N):Linked (M z p c) (M z (rot p) c):=link_field _ _
lemma lrem [NeZero N] (z:Config N) (p:Spinor) (i j:Fin N):
    Linked (rmat z p i j) (rmat z (rot p) i j):=by
  unfold rmat;rw [relative_mask,relative_mask];apply lsub (lM _ _ _)
  change Linked (if i=j then ((N:ℝ)⁻¹) • (mat z p).trace else 0) (if i=j then ((N:ℝ)⁻¹) • (mat z (rot p)).trace else 0)
  by_cases he:i=j
  · subst j;simp only [if_true]
    apply lsmul;apply lsum;intro i _;exact lM z p (i,i)
  · rw [if_neg he,if_neg he];exact lzero
lemma lmpow (A B:M2CubicPrimitive.Mat N (Op N)) (h:∀i j,Linked (A i j) (B i j)) (k:ℕ) (i j:Fin N):
    Linked ((A^k) i j) ((B^k) i j):=by
  induction k generalizing i j with
  | zero=>rw [pow_zero,pow_zero,Matrix.one_apply];split_ifs;exact lone;exact lzero
  | succ k ih=>rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply];apply lsum;intro a _;exact lmul (ih _ _) (h _ _)
def trR (z:Config N) (p:Spinor) (d:ℕ):Op N:=(rmat z p^d).trace
theorem rotate_tr [NeZero N] (z:Config N) (p:Spinor) (d:ℕ):Linked (trR z p d) (trR z (rot p) d):=by
  apply lsum;intro i _;exact lmpow _ _ (lrem z p) d i i
lemma Mneg (z:Config N) (p:Spinor) (c:Color N):M z (-p) c= -M z p c:=by
  apply LinearMap.ext;intro u;unfold M;simp [field,left_apply,Q,D_apply,K,LinearMap.neg_apply];ring
lemma rneg [NeZero N] (z:Config N) (p:Spinor):rmat z (-p)= -rmat z p:=by
  apply Matrix.ext;intro i j
  change remF (left z) (field (-p) (i,j))= -remF (left z) (field p (i,j))
  rw [relative_mask,relative_mask]
  change M z (-p) (i,j)-(if i=j then _ • (mat z (-p)).trace else 0)=
    -(M z p (i,j)-(if i=j then _ • (mat z p).trace else 0))
  have hm:mat z (-p)= -mat z p:=by ext1 u v;exact Mneg z p (u,v)
  rw [Mneg,hm,Matrix.trace_neg];split_ifs <;>simp <;>abel
lemma rot_ud:rot e0=e1:=by norm_num [rot,e0,e1]
lemma rot_du:rot e1= -e0:=by norm_num [rot,e0,e1]
lemma cubic_up [NeZero N] (z:Config N):W z (primitive N)=trR z e0 3:=actual_rel z 3
lemma odd_down [NeZero N] (z:Config N):trR z (-e0) 3= -trR z e0 3:=by simp [trR,rneg,show (3:ℕ)=2+1 by decide,pow_succ]
open scoped IsMulCommutative
def ds (z:Config N):Subalgebra ℝ (Op N):=Algebra.adjoin ℝ (Set.range fun c:Color N=>left z (dn c))
local instance (z:Config N):IsMulCommutative (ds z):=by
  apply Algebra.isMulCommutative_adjoin;rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ _
  apply sub_eq_zero.mp;rw [elementary];simp [jump,dn,field,MesonPolarization.skew]
def dv (z:Config N) (c:Color N):ds z:=⟨left z (dn c),Algebra.subset_adjoin (Set.mem_range_self _)⟩
def dlift (z:Config N):P N→ₐ[ℝ]Op N:=(ds z).val.comp (aeval (dv z))
lemma dx (z:Config N) (c:Color N):dlift z (X c)=left z (dn c):=by simp [dlift,dv]
lemma dword (z:Config N) (s:List (Color N)):dlift z (GaussianWickQuadratic.word s)=wop z (s.map dn):=by
  induction s with
  | nil=>simp [GaussianWickQuadratic.word,wop]
  | cons a s ih=>change dlift z (X a*GaussianWickQuadratic.word s)=_;rw [map_mul,dx,ih];rfl
lemma dmono (z:Config N) (e:Index N) (a:ℝ):dlift z (monomial e a)=a • wop z ((spine e).map dn):=by
  have he:monomial e a=C a*GaussianWickQuadratic.word (spine e):=by rw [word_mono,ex_spine,C_mul_monomial,mul_one]
  rw [he,map_mul,dword,show C a=algebraMap ℝ (P N) a from rfl,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_one_mul]
lemma dlift_eq (z:Config N) (f:P N):Wstar z f=dlift z f:=by
  calc _=dlift z (∑e∈f.support,monomial e (f.coeff e)):=by simp only [Wstar,map_sum,dmono]
       _=dlift z f:=congrArg _ f.as_sum.symm
def ordinaryDown (z:Config N):P N→ₐ[ℝ]Op N:=(dlift z).comp (rename Prod.swap)
lemma ox (z:Config N) (c:Color N):ordinaryDown z (X c)=M z e1 c:=by simp [ordinaryDown,dx,dn,field,e1,M]
lemma otrace (z:Config N):ordinaryDown z (generic N).trace=(mat z e1).trace:=by
  unfold Matrix.trace Matrix.diag;simp [generic,mat,ox]
lemma down_power [NeZero N] (z:Config N) (k:ℕ):ordinaryDown z (rel N k)=trR z e1 k:=by
  unfold trR rel trPower;rw [AddMonoidHom.map_trace]
  change (((strip (generic N))^k).map (ordinaryDown z).toRingHom).trace=_
  rw [Matrix.map_pow];congr 2;apply Matrix.ext;intro i j
  unfold rmat
  rw [Matrix.map_apply,strip,Matrix.sub_apply,map_sub,Matrix.smul_apply,
      smul_eq_mul,map_mul,map_mul]
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw [AlgHom.commutes,otrace,relative_mask]
  by_cases h:i=j <;>simp [generic,ox,M,field,h,Matrix.one_apply,e1,Algebra.algebraMap_eq_smul_one]
theorem cubic_down [NeZero N] (z:Config N):Wstar z (primitive N)=trR z e1 3:=by
  rw [dlift_eq,←down_power]
  change dlift z (primitive N)=dlift z (rename Prod.swap (primitive N))
  rw [primitive_transpose]
theorem gram_trace [NeZero N] (z:Config N):vacuum (trR z e0 3*trR z e1 3)=ev z (pairedBC (primitive N) (primitive N)):=by
  rw [←cubic_down,←cubic_up,operator_norm]
def bil (A B:Color N→Op N):Op N:=∑c:Color N,A c*B c.swap
def cross (A B:Color N→Op N):Op N:=(-1/4:ℝ) • (bil A B+bil B A)
lemma full_cross (z:Config N):cartan z=cross (M z e0) (M z e1):=by
  simp only [cartan,current,add_fields,add_mul,mul_add,Finset.sum_add_distrib,cross,bil,e0,e1];module
lemma link_cross {A B:Color N→Op N} (hu:∀c,Linked (A c) (B c)) (hd:∀c,Linked (B c) (-(A c))):
    Linked (cross A B) (-cross A B):=by
  have h₁:Linked (bil A B) (-bil B A):=by
    unfold bil;rw [←Finset.sum_neg_distrib];apply lsum;intro i _
    exact (show B i*(-A i.swap)= -(B i*A i.swap) from by apply LinearMap.ext;intro u;simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]) ▸ lmul (hu i) (hd i.swap)
  have h₂:Linked (bil B A) (-bil A B):=by
    unfold bil;rw [←Finset.sum_neg_distrib];apply lsum;intro i _
    exact (show (-A i)*B i.swap= -(A i*B i.swap) from by apply LinearMap.ext;intro u;simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]) ▸ lmul (hd i) (hu i.swap)
  unfold cross;convert lsmul (-1/4:ℝ) (ladd h₁ h₂) using 1 <;>module
lemma fullR (z:Config N):Linked (cartan z) (-cartan z):=by
  rw [full_cross];apply link_cross
  · intro c;simpa only [rot_ud] using lM z e0 c
  · intro c;simpa only [rot_du,Mneg] using lM z e1 c
lemma cubmem [NeZero N] (z:Config N) (p:Spinor) (d:ℕ):trR z p d∈LA z:=(closed_trace _ (rel_entry z p) d).1
lemma cmem (z:Config N):cartan z∈LA z:=by
  have h(p:Spinor):current z p∈LA z:=by
    apply (LA z).smul_mem;apply (LA z).sum_mem;intro i _;exact (LA z).mul_mem (left_mem _ _) (left_mem _ _)
  exact (LA z).sub_mem ((LA z).add_mem (h _) (h _)) (h _)
lemma ward_value [NeZero N] (z:Config N) (C:Op N) (hr:Linked C (-C)) (hc:C∈LA z)
    (d:ℝ) (hb:br C (trR z e0 3)=d • trR z e0 3):
    vacuum (C*trR z e0 3*trR z e1 3)=d/2*vacuum (trR z e0 3*trR z e1 3):=by
  have hu:Linked (trR z e0 3) (trR z e1 3):=by simpa only [rot_ud] using rotate_tr z e0 3
  have hd:Linked (trR z e1 3) (-trR z e0 3):=by simpa only [rot_du,odd_down] using rotate_tr z e1 3
  have hj:=lvac (lmul (lmul hr hu) hd)
  have hr':(-C*trR z e1 3)*(-trR z e0 3)=C*trR z e1 3*trR z e0 3:=by apply LinearMap.ext;intro u;simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,neg_neg]
  change vacuum (C*trR z e0 3*trR z e1 3)=vacuum ((-C*trR z e1 3)*(-trR z e0 3)) at hj
  rw [hr'] at hj
  have hk:=gauge_cycle z e0 3 ((LA z).mul_mem hc (cubmem z e1 3))
  change vacuum (trR z e0 3*(C*trR z e1 3))=(-1:ℝ)^3*vacuum (C*trR z e1 3*trR z e0 3) at hk
  have hx:=congrArg (fun U:Op N=>vacuum (U*trR z e1 3)) hb
  simp only [br_eq,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul] at hx
  rw [←mul_assoc] at hk;norm_num at hk;linarith
theorem physical_cartan [NeZero N] (z:Config N):
    vacuum (cartan z*trR z e0 3*trR z e1 3)=(3/2:ℝ)*ev z (pairedBC (primitive N) (primitive N)):=by
  rw [←gram_trace];apply ward_value _ _ (fullR _) (cmem _)
  rw [←cubic_up];exact (cubic_highest z).1
#print axioms gram_trace
#print axioms physical_cartan
end
end AdS4CFT3.M2FlavorRotation

