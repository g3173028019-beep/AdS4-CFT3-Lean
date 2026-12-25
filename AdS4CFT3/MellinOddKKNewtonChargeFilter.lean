import AdS4CFT3.MellinOddKKFusedWardSource
import Mathlib.Algebra.Group.ForwardDiff
/-!
# How Newton order consumes the joint degree of a Mellin angular wave

Charge and angular-node polynomials are represented by finite sums of
separable products. A k-th Newton difference kills every piece whose
node degree is below k. The surviving charge degree is therefore at
most the joint degree minus k. No angular source evaluation is required
for this cancellation.
-/
namespace AdS4CFT3.MellinOddKKNewtonChargeFilter
open Finset Polynomial
open MellinOddKKFusedWardSource (sign)
noncomputable section
abbrev Piece:=ℚ[X]×ℚ[X]
abbrev Wave:=ℚ→ℕ→ℚ
def val (L:List Piece) (p:ℚ) (m:ℕ):ℚ:=match L with
  | []=>0
  | a::t=>a.1.eval p*a.2.eval (m:ℚ)+val t p m
def order (D M:ℕ) (a:Piece):Prop:=a.1.natDegree+a.2.natDegree≤D ∧ a.2.natDegree≤M
def Good (D M:ℕ) (f:Wave):Prop:=∃L:List Piece,(∀a∈L,order D M a) ∧ ∀p m,val L p m=f p m

theorem extend {d m e n:ℕ} {f:Wave} (F:Good d m f) (h:d≤e) (k:m≤n):Good e n f:=by
  obtain ⟨L,T,V⟩:=F
  exact ⟨L,fun a ha=>⟨(T a ha).1.trans h,(T a ha).2.trans k⟩,V⟩
theorem replace {D M:ℕ} {f g:Wave} (F:Good D M f) (e:∀p m,f p m=g p m):Good D M g:=by
  obtain ⟨L,T,V⟩:=F;exact ⟨L,T,fun p m=>(V p m).trans (e p m)⟩

theorem piece (a b:ℚ[X]) {D M:ℕ} (h:a.natDegree+b.natDegree≤D) (k:b.natDegree≤M):
    Good D M (fun p m=>a.eval p*b.eval (m:ℚ)) :=by
  refine ⟨[(a,b)],?_,fun p m=>by simp [val]⟩
  intro v hv;simp only [List.mem_singleton] at hv;subst v;exact ⟨h,k⟩
theorem independent (a:ℚ[X]) {D:ℕ} (h:a.natDegree≤D):Good D 0 (fun p _=>a.eval p):=by
  simpa using piece a 1 (D:=D) (M:=0) (by simpa using h) (by simp)
theorem polar (a:ℚ[X]) {D:ℕ} (h:a.natDegree≤D):Good D D (fun _ m=>a.eval (m:ℚ)):=by
  simpa using piece 1 a (D:=D) (M:=D) (by simpa using h) h
theorem nil (D M:ℕ):Good D M (fun _ _=>0):=⟨[],by simp,fun _ _=>rfl⟩

theorem join (L K:List Piece) (p:ℚ) (m:ℕ):val (L++K) p m=val L p m+val K p m:=by
  induction L with
  | nil=>simp [val]
  | cons h L ih=>simp [val,ih,add_assoc]
theorem add {D M:ℕ} {f g:Wave} (F:Good D M f) (G:Good D M g):
    Good D M (fun p m=>f p m+g p m):=by
  obtain ⟨L,T,V⟩:=F;obtain ⟨K,S,W⟩:=G
  refine ⟨L++K,fun a ha=>(List.mem_append.mp ha).elim (T a) (S a),?_⟩
  intro p m;rw [join,V,W]

def cross (a b:Piece):Piece:=(a.1*b.1,a.2*b.2)
def product (L K:List Piece):List Piece:=L.flatMap fun a=>K.map (cross a)
theorem slice_val (a:Piece) (K:List Piece) (p:ℚ) (m:ℕ):
    val (K.map (cross a)) p m=(a.1.eval p*a.2.eval (m:ℚ))*val K p m:=by
  induction K with
  | nil=>simp [val]
  | cons h K ih=>simp [val,cross,ih];ring

theorem product_val (L K:List Piece) (p:ℚ) (m:ℕ):val (product L K) p m=val L p m*val K p m:=by
  induction L with
  | nil=>simp [product,val]
  | cons h L ih=>
    change val (K.map (cross h)++product L K) p m=_
    rw [join,slice_val,ih];simp [val,add_mul]
theorem mul {d m e n:ℕ} {f g:Wave} (F:Good d m f) (G:Good e n g):
    Good (d+e) (m+n) (fun p k=>f p k*g p k):=by
  obtain ⟨L,T,V⟩:=F;obtain ⟨K,S,W⟩:=G
  refine ⟨product L K,?_,fun p k=>by rw [product_val,V,W]⟩
  intro x hx
  obtain ⟨a,ha,hx⟩:=List.mem_flatMap.mp hx
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx
  have A:=T _ ha;have B:=S _ hb
  have H:(a.1*b.1).natDegree≤a.1.natDegree+b.1.natDegree:=natDegree_mul_le ..
  have I:(a.2*b.2).natDegree≤a.2.natDegree+b.2.natDegree:=natDegree_mul_le ..
  change (a.1*b.1).natDegree+(a.2*b.2).natDegree≤d+e ∧ (a.2*b.2).natDegree≤m+n
  unfold order at A B
  omega

theorem finite {ι:Type*} (I:Finset ι) {D M:ℕ} (f:ι→Wave)
    (H:∀i∈I,Good D M (f i)):Good D M (fun p m=>∑i∈I,f i p m):=by
  classical
  induction I using Finset.induction_on with
  | empty=>simpa using nil D M
  | insert a S notMem ih=>
    simp_rw [Finset.sum_insert notMem]
    exact add (H _ (mem_insert_self ..)) (ih (fun i hi=>H i (mem_insert_of_mem hi)))

def moment (k:ℕ) (b:ℚ[X]):ℚ:=∑m∈range (k+1),sign k m*b.eval (m:ℚ)
theorem killed {b:ℚ[X]} {k:ℕ} (h:b.natDegree<k):moment k b=0:=by
  have Z:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) (0:ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at Z
  simp only [Pi.zero_apply,nsmul_eq_mul,mul_one,zero_add,zsmul_eq_mul,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at Z
  unfold moment
  calc
    _ = (-1:ℚ)^k*(∑m∈range (k+1),((-1:ℚ)^(k-m)*(k.choose m:ℚ))*b.eval (m:ℚ)) :=by
      rw [Finset.mul_sum];apply sum_congr rfl;intro m hm
      have M:m≤k:=by have:=mem_range.mp hm;omega
      have E:(-1:ℚ)^k*(-1)^(k-m)=(-1)^m:=by
        rw [←pow_add,show k+(k-m)=2*(k-m)+m by omega,pow_add,pow_mul];norm_num
      unfold sign;linear_combination -(k.choose m:ℚ)*b.eval (m:ℚ)*E
    _ = 0:=by rw [Z,mul_zero]

def contract (k:ℕ):List Piece→ℚ[X]
  | []=>0
  | a::L=>C (moment k a.2)*a.1+contract k L
theorem contract_val (L:List Piece) (k:ℕ) (p:ℚ):
    (contract k L).eval p=∑m∈range (k+1),sign k m*val L p m:=by
  induction L with
  | nil=>simp [contract,val]
  | cons a L ih=>
    simp only [contract,eval_add,eval_mul,eval_C,ih,val,mul_add,Finset.sum_add_distrib,moment,Finset.sum_mul]
    congr 1;apply sum_congr rfl;intro m _;ring

theorem budget (D M:ℕ) (L:List Piece) (lim:∀a∈L,order D M a) (k:ℕ):
    (contract k L).natDegree≤D-k:=by
  induction L with
  | nil=>simp [contract]
  | cons a L ih=>
    apply (natDegree_add_le ..).trans
    apply max_le _ (ih (fun x hx=>lim x (by simp [hx])))
    by_cases B:a.2.natDegree<k
    · simp [killed B]
    · exact (natDegree_C_mul_le ..).trans (by have W:=(lim a (by simp)).1;omega)

theorem clear {D M:ℕ} {f:Wave} (F:Good D M f) (k:ℕ):
    ∃P:ℚ[X],P.natDegree≤D-k ∧ ∀p,P.eval p=∑m∈range (k+1),sign k m*f p m:=by
  obtain ⟨L,T,V⟩:=F
  exact ⟨contract k L,budget D M L T k,fun p=>by rw [contract_val];simp only [V]⟩
theorem disappears {D M:ℕ} {f:Wave} (F:Good D M f) {k:ℕ} (high:M<k) (p:ℚ):
    (∑m∈range (k+1),sign k m*f p m)=0:=by
  obtain ⟨L,T,V⟩:=F
  have Z:contract k L=0:=by
    clear V
    induction L with
    | nil=>rfl
    | cons a L ih=>
      simp only [contract,killed (((T a (by simp)).2).trans_lt high),map_zero,zero_mul,zero_add]
      exact ih (fun x hx=>T x (by simp [hx]))
  have E:=contract_val L k p
  rw [Z,eval_zero] at E
  simpa only [V] using E.symm
#print axioms clear
end
end AdS4CFT3.MellinOddKKNewtonChargeFilter
