import AdS4CFT3.M2NonabelianWard
/-! # Constructive color-covariant tests: generators, framing, products, traces -/
namespace AdS4CFT3.M2GaugeCovariants
noncomputable section
open Finset MvPolynomial M2GasLoopIBP M2FramingWick M2GaugeDiagonal M2ColorTestAlgebra M2NonabelianWard
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
def br (a b:End n):End n:=a*b-b*a
lemma br_lmul (a b c:End n):br (a*b) c=a*br b c+br a c*b:=by simp only [br,mul_sub,sub_mul,mul_add,add_mul,mul_assoc];abel
lemma br_rmul (a b c:End n):br a (b*c)=br a b*c+b*br a c:=by simp only [br,mul_sub,sub_mul,mul_add,add_mul,mul_assoc];abel
lemma br_add (a b c:End n):br (a+b) c=br a c+br b c:=by simp only [br,mul_sub,sub_mul,mul_add,add_mul,mul_assoc];abel
lemma br_sub (a b c:End n):br (a-b) c=br a c-br b c:=by simp only [br,mul_sub,sub_mul,mul_add,add_mul,mul_assoc];abel
lemma br_sum {ι:Type*}(s:Finset ι)(v:ι→End n)(b:End n):br (∑i∈s,v i) b=∑i∈s,br (v i) b:=by simp [br,sum_mul,mul_sum,sum_sub_distrib]
lemma rep_gen (a:Letter n):rep (gen a)=op a:=by apply LinearMap.ext;intro u;exact rep_mon [a] u
def sign:Letter n→ℝ | adj _ _ false | J _=>2 | adj _ _ true | I _=> -2
lemma sign_pos (s:Pair n):sign (pos s)=2:=by rcases s with i|⟨i,j⟩ <;>rfl
lemma sign_neg (s:Pair n):sign (neg s)= -2:=by rcases s with i|⟨i,j⟩ <;>rfl
lemma jump (a b:Letter n):coeff a b-coeff b a=C (if b=mate a then sign a else 0):=by
  have c2:(C (2:ℝ):Pol n)=2:=by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num
  by_cases h:b=mate a
  · subst b;simp only [coeff,M2FramedKMS.mate_mate,if_pos rfl]
    rcases exhaustive a with ⟨s,rfl⟩|⟨s,rfl⟩ <;>simp only [mate_pos,mate_neg,bias_pos,bias_neg,sign_pos,sign_neg,if_true,map_neg,c2] <;>ring
  · have h':a≠mate b:=by intro e;apply h;rw [e,M2FramedKMS.mate_mate]
    simp [coeff,h,h']
lemma elementary (a b:Letter n):br (op a) (op b)=if b=mate a then sign a • (1:End n) else 0:=by
  apply LinearMap.ext;intro u;change L a (L b u)-L b (L a u)=_
  rw [M2CentralWard.swap,jump]
  split_ifs <;>simp [up,Algebra.smul_def,algebraMap_eq]
def part (a b c:Letter n):End n:=(if c=mate b then sign b • op a else 0)+(if c=mate a then sign a • op b else 0)
lemma bilinear (a b c:Letter n):br (op a*op b) (op c)=part a b c:=by
  simp only [br_lmul,elementary,part,mul_ite,ite_mul,mul_zero,zero_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
lemma mu_gen (i j:Fin n)(c:Letter n):br (rep (mu i j)) (op c)=
    (∑k:Fin n,(part (adj i k false) (adj k j true) c-part (adj k j false) (adj i k true) c))+part (I j) (J i) c:=by
  simp only [mu,map_add,map_sum,map_sub,map_mul,rep_gen,br_add,br_sum,br_sub,bilinear]
lemma adj_transform (i j a b:Fin n)(r:Bool):
    br (rep (mu i j)) (op (adj a b r))=(2:ℝ) • ((if i=b then op (adj a j r) else 0)-(if j=a then op (adj i b r) else 0)):=by
  rw [mu_gen]
  cases r <;>by_cases hi:i=b <;>by_cases hj:j=a <;>simp_all [part,mate,sign,sum_sub_distrib,smul_sub,eq_comm] <;>module
lemma i_transform (i j a:Fin n):br (rep (mu i j)) (op (I a))=if i=a then (2:ℝ) • op (I j) else 0:=by
  rw [mu_gen];simp [part,mate,sign,eq_comm]
lemma j_transform (i j a:Fin n):br (rep (mu i j)) (op (J a))=if j=a then (-2:ℝ) • op (J i) else 0:=by
  rw [mu_gen];simp [part,mate,sign,eq_comm]
lemma cov_iff (B:Test n):Cov B ↔ ∀i j k l,br (rep (mu i j)) (rep (B k l))=
    (2:ℝ) • ((if i=l then rep (B k j) else 0)-(if j=k then rep (B i l) else 0)):=by simp [Cov,br]
def adjoint (r:Bool):Test n:=fun i j=>gen (adj i j r)
def frame:Test n:=fun i j=>gen (I j)*gen (J i)
lemma cov_adjoint (r:Bool):Cov (adjoint (n:=n) r):=by rw [cov_iff];intro i j k l;simp only [adjoint,rep_gen];exact adj_transform _ _ _ _ _
lemma cov_frame:Cov (frame (n:=n)):=by
  rw [cov_iff];intro i j k l
  simp only [frame,map_mul,rep_gen,br_rmul,i_transform,j_transform]
  by_cases a:i=l <;>by_cases b:j=k <;>simp_all [smul_sub,smul_mul_assoc,mul_smul_comm] <;>module
lemma br_plus (a b c:End n):br a (b+c)=br a b+br a c:=by simp only [br,add_mul,mul_add];abel
lemma br_rsum {ι:Type*}(s:Finset ι)(v:ι→End n)(b:End n):br b (∑i∈s,v i)=∑i∈s,br b (v i):=by simp [br,sum_mul,mul_sum,sum_sub_distrib]
def addT (B C:Test n):Test n:=fun i j=>B i j+C i j
def mulT (B C:Test n):Test n:=fun i j=>∑a:Fin n,B i a*C a j
def sc (r:ℝ)(B:Test n):Test n:=fun i j=>r • B i j
def tr (B:Test n):E n:=∑i:Fin n,B i i
def sing (e:E n):Test n:=fun i j=>if i=j then e else 0
lemma cov_add {B C:Test n}(b:Cov B)(c:Cov C):Cov (addT B C):=by
  rw [cov_iff] at b c ⊢;intro i j k l
  by_cases x:i=l <;>by_cases y:j=k <;>simp [addT,b,c,br_plus,x,y] <;>module
lemma cov_scale {B:Test n}(b:Cov B)(r:ℝ):Cov (sc r B):=by
  have smul_br (x y:End n):br x (r • y)=r • br x y:=by simp [br,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [cov_iff] at b ⊢;intro i j k l
  by_cases x:i=l <;>by_cases y:j=k <;>simp [sc,b,smul_br,x,y] <;>module
lemma delta_neg (F:Fin n→End n)(j:Fin n)(v:End n):
    (∑a:Fin n,F a*(-(if j=a then v else 0)))= -(F j*v):=by
  rw [sum_eq_single j] <;>simp_all [eq_comm]
  exact mul_neg (F j) v
lemma cov_mul {B C:Test n}(b:Cov B)(c:Cov C):Cov (mulT B C):=by
  rw [cov_iff] at b c ⊢;intro i j k l
  simp only [mulT,map_sum,map_mul,br_rsum,br_rmul,b,c]
  by_cases x:i=l <;>by_cases y:j=k <;>
    simp [x,y,smul_sub,sub_mul,mul_sub,mul_ite,ite_mul,smul_mul_assoc,mul_smul_comm,mul_neg,sum_neg_distrib,sum_sub_distrib,sum_add_distrib,←smul_sum] <;>rw [delta_neg,mul_smul_comm] <;>module
lemma commute_trace {B:Test n}(b:Cov B)(i j:Fin n):br (rep (mu i j)) (rep (tr B))=0:=by
  rw [cov_iff] at b;simp [tr,br_rsum,b,←smul_sum,sum_sub_distrib]
/-- Gauge-singlet traces can multiply any open covariant and stay admissible. -/
lemma cov_sing {e:E n}(h:∀i j,br (rep (mu i j)) (rep e)=0):Cov (sing e):=by
  rw [cov_iff];intro i j k l
  have zz:br (rep (mu i j)) (rep (sing e k l))=0:=by
    by_cases g:k=l
    · simp only [sing,if_pos g];exact h i j
    · simp [sing,g,br]
  rw [zz];by_cases b:i=l <;>by_cases c:j=k <;>simp [sing,b,c,eq_comm]
lemma cov_trace {B:Test n}(b:Cov B):Cov (sing (tr B)):=cov_sing (commute_trace b)
inductive Generated :Test n→Prop
| X (q:Bool):Generated (adjoint q)
| IJ:Generated frame
| add {B C}:Generated B→Generated C→Generated (addT B C)
| scale (r:ℝ) {B}:Generated B→Generated (sc r B)
| mul {B C}:Generated B→Generated C→Generated (mulT B C)
| trace {B}:Generated B→Generated (sing (tr B))
theorem generated_cov {B:Test n}(g:Generated B):Cov B:=by
  induction g with
  | X q=>exact cov_adjoint q | IJ=>exact cov_frame
  | add _ _ b c=>exact cov_add b c | scale _ _ b=>exact cov_scale b _
  | mul _ _ b c=>exact cov_mul b c | trace _ b=>exact cov_trace b
/-- No covariance hypothesis: exact nonabelian Ward for every constructively built
open matrix word, including arbitrary traces and networks of framing bilinears. -/
theorem generated_ward {B:Test n}(g:Generated B):(∑i:Fin n,∑j:Fin n,eval (mu i j*B j i))=
      -(∑i:Fin n,eval (B i i)):=nonabelian (generated_cov g)
#print axioms cov_frame
#print axioms generated_ward

end
end AdS4CFT3.M2GaugeCovariants
