import AdS4CFT3.M2RankThreeCoupling
/-! # The actual finite-rank relative stress sl₂ and its untwisted trace -/
namespace AdS4CFT3.M2StressWardAlgebra
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2GaugeKMS M2FlavorRotation M2RankThreeCoupling MesonPolarization Finset
open scoped BigOperators
variable {N:ℕ}
def U (z:Config N):Op N:=trR z e0 2
def V (z:Config N):Op N:=trR z e1 2
def H (z:Config N):Op N:=Hrel z
lemma grade_relative [NeZero N] (z:Config N) (p:Spinor) (d:ℕ):
    br (H z) (trR z p d)=br (cartan z) (trR z p d):=by
  have h:opCom (trR z p d) (cartan z-Hrel z)=0:=sub_eq_zero.mpr (Cartan_difference z p d).eq
  rw [map_sub] at h;exact (sub_eq_zero.mp h).symm
theorem HU [NeZero N] (z:Config N):br (H z) (U z)=(2:ℝ) • U z:=by rw [U,grade_relative];exact posG z 2
theorem HV [NeZero N] (z:Config N):br (H z) (V z)=(-2:ℝ) • V z:=by rw [V,grade_relative];exact negG z 2
lemma current_raw (z:Config N) (p:Spinor):bil (M z p) (M z p)=(4:ℝ) • current z p:=by
  rw [current,smul_smul];norm_num [bil]
lemma raise_rel [NeZero N] (z:Config N) (c:Color N):br (current z e0) (rem z e1 c)=rem z e0 c:=by
  have he(i:Color N):br (current z e0) (M z e1 i)=M z e0 i:=by rw [current_field];norm_num [skew,e0,e1]
  have htr:br (current z e0) (mat z e1).trace=(mat z e0).trace:=by
    change (br _) (∑i:Fin N,M z e1 (i,i))=∑i:Fin N,M z e0 (i,i);simp_rw [map_sum,he]
  unfold rem rmat;rw [relative_mask,relative_mask]
  change br (current z e0) (M z e1 c-(if c.1=c.2 then ((N:ℝ)⁻¹) • (mat z e1).trace else 0))=
    M z e0 c-(if c.1=c.2 then ((N:ℝ)⁻¹) • (mat z e0).trace else 0)
  rw [map_sub,he];split_ifs <;>simp [htr]
lemma raise_quadratic [NeZero N] (z:Config N):br (current z e0) (V z)=
    bil (rem z e0) (rem z e1)+bil (rem z e1) (rem z e0):=by
  rw [V,tr2];simp only [bil,map_sum,br_mul,raise_rel,Finset.sum_add_distrib]
theorem UV [NeZero N] (z:Config N):br (U z) (V z)=(-16:ℝ) • H z:=by
  have he:opCom (V z) (bil (M z e0) (M z e0)-bil (rem z e0) (rem z e0))=0:=
    sub_eq_zero.mpr (diff_comm z e0 e0 e1 2).eq
  rw [map_sub] at he
  have he':br (bil (rem z e0) (rem z e0)) (V z)=br (bil (M z e0) (M z e0)) (V z):=(sub_eq_zero.mp he).symm
  rw [U,tr2,he',current_raw,br_smul_left,raise_quadratic]
  unfold H Hrel cross;rw [smul_smul];norm_num
lemma even_pair [NeZero N] (z:Config N) (p q:Spinor):Test z 1 (bil (rem z p) (rem z q)):=by
  apply M2GaugeKMS.tsum;intro c _
  have hh:=tmul (rel_entry z p c.1 c.2) (rel_entry z q c.2 c.1)
  rw [wt_mul,wt_diag] at hh;norm_num at hh;exact hh
theorem even_stress [NeZero N] (z:Config N):Test z 1 (U z) ∧ Test z 1 (V z) ∧ Test z 1 (H z):=by
  rw [U,V,tr2,tr2];exact ⟨even_pair _ _ _,even_pair _ _ _,tsmul (tadd (even_pair _ _ _) (even_pair _ _ _)) _⟩
lemma Mlinear (z:Config N) (p:Spinor) (c:Color N):M z p c=p.1 • M z e0 c+p.2 • M z e1 c:=by
  apply LinearMap.ext;intro u
  simp [M,field,e0,e1,left_apply,Q,D_apply,K,LinearMap.smul_apply,Algebra.smul_def];ring
lemma Rlinear [NeZero N] (z:Config N) (p:Spinor):rem z p=p.1 • rem z e0+p.2 • rem z e1:=by
  have htr:(mat z p).trace=p.1 • (mat z e0).trace+p.2 • (mat z e1).trace:=by
    change (∑i:Fin N,M z p (i,i))=_;simp_rw [Mlinear z p,Finset.sum_add_distrib,←Finset.smul_sum];rfl
  funext c
  change remF (left z) (field p c)=p.1 • remF (left z) (field e0 c)+p.2 • remF (left z) (field e1 c)
  rw [relative_mask,relative_mask,relative_mask]
  change M z p c-(if c.1=c.2 then ((N:ℝ)⁻¹) • (mat z p).trace else 0)=
    p.1 • (M z e0 c-(if c.1=c.2 then ((N:ℝ)⁻¹) • (mat z e0).trace else 0))+
    p.2 • (M z e1 c-(if c.1=c.2 then ((N:ℝ)⁻¹) • (mat z e1).trace else 0))
  rw [Mlinear z p,htr];split_ifs <;>simp only [smul_sub,smul_add,smul_zero] <;>module
lemma blin (A B C D:Color N→Op N) (s t u v:ℝ):
    bil (s • A+t • B) (u • C+v • D)=(s*u) • bil A C+(s*v) • bil A D+(t*u) • bil B C+(t*v) • bil B D:=by
  simp only [bil,Pi.add_apply,Pi.smul_apply,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.sum_add_distrib,←Finset.smul_sum,smul_add,smul_smul];module
theorem polarization [NeZero N] (z:Config N) (p:Spinor):trR z p 2=p.1^2 • U z+p.2^2 • V z-(4*p.1*p.2) • H z:=by
  rw [tr2,Rlinear z p,blin];unfold U V H Hrel cross;rw [tr2,tr2];module

inductive Letter | u | v | h deriving DecidableEq, Repr
open Letter
def gen (z:Config N):Letter→Op N | u=>U z | v=>V z | h=>H z
def constants:Letter→Letter→ℝ×Letter
| u,v=>(-16,h) | v,u=>(16,h) | h,u=>(2,u) | u,h=>(-2,u)
| h,v=>(-2,v) | v,h=>(2,v) | _,_=>(0,h)
lemma reverse_br {A B C:Op N} {s:ℝ} (hh:br A B=s • C):br B A=(-s) • C:=by
  calc br B A = -(br A B):=by rw [br_eq,br_eq];abel
       _ = (-s) • C:=by rw [hh];module
lemma brackets [NeZero N] (z:Config N) (a b:Letter):br (gen z a) (gen z b)=(constants a b).1 • gen z (constants a b).2:=by
  cases a <;>cases b <;>simp only [gen,constants,zero_smul]
  · rw [br_eq,sub_self]
  · exact UV z
  · exact reverse_br (HU z)
  · simpa only [neg_neg] using reverse_br (UV z)
  · rw [br_eq,sub_self]
  · simpa only [neg_neg] using reverse_br (HV z)
  · exact HU z
  · exact HV z
  · rw [br_eq,sub_self]
lemma gen_test [NeZero N] (z:Config N) (a:Letter):Test z 1 (gen z a):=by
  cases a;exact (even_stress z).1;exact (even_stress z).2.1;exact (even_stress z).2.2
def word (z:Config N):List Letter→Op N | []=>1 | a::l=>gen z a*word z l
lemma word_join (z:Config N) (l r:List Letter):word z (l++r)=word z l*word z r:=by
  induction l with | nil=>simp [word] | cons a l ih=>simp [word,ih,mul_assoc]
lemma word_mem [NeZero N] (z:Config N) (l:List Letter):word z l∈LA z:=by
  induction l with | nil=>exact (LA z).one_mem | cons a l ih=>exact (LA z).mul_mem (gen_test z a).1 ih
def trace (z:Config N) (l:List Letter):ℝ:=vacuum (word z l)
theorem cycle [NeZero N] (z:Config N) (a:Letter) (l:List Letter):trace z (a::l)=trace z (l++[a]):=by
  unfold trace;rw [word_join];simp only [word,mul_one]
  simpa only [one_mul] using (gen_test z a).2 (word z l) (word_mem z l)
theorem swap [NeZero N] (z:Config N) (p q:List Letter) (a b:Letter):
  trace z (p++a::b::q)-trace z (p++b::a::q)=(constants a b).1*trace z (p++(constants a b).2::q):=by
  have ht:=congrArg (fun x:Op N=>vacuum (word z p*x*word z q)) (brackets z a b)
  change vacuum (word z p * (br (gen z a) (gen z b)) * word z q)=vacuum (word z p*((constants a b).1 • gen z (constants a b).2)*word z q) at ht
  rw [br_eq,mul_sub,sub_mul,map_sub,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul] at ht
  simpa only [trace,word_join,word,mul_assoc] using ht
/-- Insertion of the adjoint action in every slot, with order kept. -/
def response (z:Config N) (a:Letter) (p:List Letter):List Letter→ℝ
| []=>0
| b::q=>(constants a b).1*trace z (p++(constants a b).2::q)+response z a (p++[b]) q
lemma response_eq [NeZero N] (z:Config N) (a:Letter) (p q:List Letter):
    response z a p q=vacuum (word z p*br (gen z a) (word z q)):=by
  induction q generalizing p with
  | nil=>simp [response,word,br_eq]
  | cons b q ih=>
    rw [response,ih,trace,word_join,word_join];simp only [word,mul_one,br_mul,brackets,mul_add,map_add]
    simp only [word,mul_one,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,trace,word_join,mul_assoc]
theorem ward [NeZero N] (z:Config N) (a:Letter) (q:List Letter):response z a [] q=0:=by
  rw [response_eq,word,one_mul,br_eq,map_sub,(gen_test z a).2 _ (word_mem z q),one_mul,sub_self]
def wt:Letter→ℝ | u=>2 | v=>(-2) | h=>0
def weight:List Letter→ℝ | []=>0 | a::q=>wt a+weight q
lemma word_grade [NeZero N] (z:Config N) (q:List Letter):grade (H z) (weight q) (word z q):=by
  induction q with
  | nil=>simp [weight,word,grade,br_eq]
  | cons a q ih=>
    apply gmul _ ih;cases a
    · exact HU z
    · exact HV z
    · simp [gen,wt,grade,br_eq]
theorem off_weight [NeZero N] (z:Config N) (q:List Letter) (hq:weight q≠0):trace z q=0:=by
  have hh:=congrArg vacuum (word_grade z q)
  change vacuum (br (H z) (word z q))=vacuum (weight q • word z q) at hh
  rw [br_eq,map_sub,(even_stress z).2.2.2 _ (word_mem z q),one_mul,sub_self,map_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hq

#print axioms UV
#print axioms polarization
#print axioms ward
#print axioms off_weight
end
end AdS4CFT3.M2StressWardAlgebra

