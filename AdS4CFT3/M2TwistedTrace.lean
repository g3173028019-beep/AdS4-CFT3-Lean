import AdS4CFT3.M2RealFIWard
import AdS4CFT3.M2GaugeReduction
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
/-! # Thermal parity-twisted trace on the entire microscopic invariant algebra
Each covariant elementary field has a nontrivial Cartan fugacity. These disappear
only after imposing operator gauge invariance, not by setting eigenvalues to zero. -/
namespace AdS4CFT3.M2TwistedTrace
noncomputable section
open Finset MeasureTheory Real Polynomial M2GasLoopAlgebra M2GasLoopIBP M2FramingWick M2FramedKMS M2ColorTestAlgebra M2GaugeCovariants M2GaugeReduction
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
def chars (f:Letter n→ℝ):E n→ₐ[ℝ] E n:=MonoidAlgebra.lift ℝ (E n) _ (FreeMonoid.lift fun a=>f a • gen a)
lemma chars_mon (f:Letter n→ℝ)(w:List (Letter n)):chars f (mon w)=(w.map f).prod • mon w:=by
  induction w with
  | nil=>change chars f (1:E n)=_;rw [map_one];simp only [List.map_nil,List.prod_nil,one_smul];rfl
  | cons a w ih=>
    rw [mon_cons,map_mul,ih]
    have e:chars f (gen a)=f a • gen a:=by simp [chars,gen,mon]
    rw [e];simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]
def parity (n:ℕ):E n→ₐ[ℝ] E n:=chars (fun _=> -1)
def energy (z:Cfg n)(w:List (Letter n)):ℝ:=(w.map fun a=> -(2*root z a)).sum
def boost (z:Cfg n):E n→ₐ[ℝ] E n:=chars (fun a=>exp (-(2*root z a)))
lemma parity_mon (w:List (Letter n)):parity n (mon w)=(-1:ℝ)^w.length • mon w:=by
  rw [parity,chars_mon];congr 1;induction w with |nil=>simp |cons a w ih=>simp [ih,pow_succ,mul_comm]
lemma boost_mon (z:Cfg n)(w:List (Letter n)):boost z (mon w)=exp (energy z w) • mon w:=by
  rw [boost,chars_mon];congr 1;induction w with |nil=>simp [energy] |cons a w ih=>simp [energy] at ih ⊢;rw [ih,exp_add]
lemma block (z:Cfg n)(u w:List (Letter n)):
    atPoint z (W (u++w))=(-1:ℝ)^w.length*exp (energy z w)*atPoint z (W (w++u)):=by
  induction w generalizing u with
  | nil=>simp [energy]
  | cons a w ih=>
    rw [show u++a::w=(u++[a])++w by simp,ih,←List.append_assoc w u [a],cyclic]
    simp [energy,exp_add,pow_succ];ring
lemma block_poly (z:Cfg n)(u w:List (Letter n)):
    atPoint z (val (mon u*parity n (mon w)))=atPoint z (val (boost z (mon w)*mon u)):=by
  rw [parity_mon,boost_mon,mul_smul_comm,smul_mul_assoc,←mon_app,←mon_app,map_smul,map_smul,map_smul,map_smul,val_mon,val_mon,block]
  simp only [smul_eq_mul,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow]
theorem open_kms (z:Cfg n)(B A:E n):
    atPoint z (val (B*parity n A))=atPoint z (val (boost z A*B)):=by
  induction A using MonoidAlgebra.induction_on with
  | of w=>
    induction B using MonoidAlgebra.induction_on with
    | of v=>exact block_poly z v.toList w.toList
    | add x y h k=>simp only [add_mul,mul_add,map_add,h,k]
    | smul r x h=>simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,h]
  | add x y h k=>simp only [map_add,add_mul,mul_add,h,k]
  | smul r x h=>simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_eq_mul,h]
#print axioms open_kms
def driver (z:Cfg n):End n:=∑i:Fin n,z i • rep (mu i i)
def derivation (z:Cfg n):Module.End ℝ (End n) where
  toFun:=br (driver z)
  map_add' a b:=br_plus _ _ _
  map_smul' r a:=by simp [br,smul_mul_assoc,mul_smul_comm,smul_sub]
lemma br_smulL (r:ℝ)(x y:End n):br (r • x) y=r • br x y:=by simp [br,smul_mul_assoc,mul_smul_comm,smul_sub]
lemma eigenLetter (z:Cfg n)(a:Letter n):derivation z (op a)=(-(2*root z a)) • op a:=by
  change br (∑i:Fin n,z i • rep (mu i i)) (op a)=_
  rw [br_sum];simp only [br_smulL]
  cases a with
  | adj a b c=>simp [adj_transform,root,smul_sub,smul_ite,sum_sub_distrib,smul_smul,sub_smul];module
  | I a=>simp [i_transform,root,smul_ite,smul_smul];module
  | J a=>simp [j_transform,root,smul_ite,smul_smul];module
lemma eigenWord (z:Cfg n)(w:List (Letter n)):derivation z (rep (mon w))=energy z w • rep (mon w):=by
  induction w with
  | nil=>change derivation z (rep (1:E n))=_;rw [map_one];simp [derivation,br,energy]
  | cons a w ih=>
    rw [mon_cons,map_mul,rep_gen]
    change br (driver z) (op a*rep (mon w))=_
    rw [br_rmul]
    change derivation z (op a)*rep (mon w)+op a*derivation z (rep (mon w))=_
    rw [eigenLetter,ih];simp [energy,add_smul,smul_mul_assoc,mul_smul_comm]
lemma finite_spectrum (z:Cfg n)(x:E n):∃s:Finset ℝ, ∀p:Polynomial ℝ,(∀r∈s,p.eval r=exp r)→
    (aeval (derivation z) p) (rep x)=rep (boost z x):=by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of w=>
    refine ⟨{energy z w.toList},?_⟩;intro p hp
    change (aeval (derivation z) p) (rep (mon w.toList))=rep (boost z (mon w.toList))
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (eigenWord z w.toList),hp _ (mem_singleton_self _),boost_mon,map_smul]
  | add x y hx hy=>
    obtain ⟨s,hs⟩:=hx;obtain ⟨t,ht⟩:=hy
    refine ⟨s∪t,?_⟩;intro p hp
    simp only [map_add,hs p (fun r hr=>hp r (mem_union_left _ hr)),ht p (fun r hr=>hp r (mem_union_right _ hr))]
  | smul r x hx=>
    obtain ⟨s,hs⟩:=hx
    refine ⟨s,?_⟩;intro p hp;simp only [map_smul,hs p hp]
lemma invariant_static (z:Cfg n)(a:gauge n):derivation z (rep (a:E n))=0:=by
  change br (∑i:Fin n,z i • rep (mu i i)) (rep (a:E n))=_
  rw [br_sum];simp only [br_smulL,(gauge_iff _).mp a.property,smul_zero,sum_const_zero]
/-- Finite algebraic functional calculus; no topological completion or exponential on operator space. -/
theorem freeze (z:Cfg n)(a:gauge n):rep (boost z (a:E n))=rep (a:E n):=by
  classical
  obtain ⟨s,hs⟩:=finite_spectrum z (a:E n)
  let t:=insert 0 s
  let p:=Lagrange.interpolate t id exp
  have hp(r:ℝ)(hr:r∈t):p.eval r=exp r:=Lagrange.eval_interpolate_at_node exp (Set.injOn_id _) hr
  have h0:derivation z (rep (a:E n))=(0:ℝ) • rep (a:E n):=by rw [invariant_static,zero_smul]
  have h:=(hs p (fun r hr=>hp r (mem_insert_of_mem hr))).symm
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul h0,hp 0 (mem_insert_self ..),exp_zero,one_smul] at h
  exact h
#print axioms freeze
theorem fixed_kms (z:Cfg n)(x:gauge n)(y:E n):
    atPoint z (val (y*parity n (x:E n)))=atPoint z (val ((x:E n)*y)):=by
  rw [open_kms];change atPoint z (readout (rep (boost z (x:E n)*y)))=atPoint z (readout (rep ((x:E n)*y)))
  simp only [map_mul rep,freeze]
theorem actual (ζ:ℝ)(x:gauge n)(y:E n):M2RealFIWard.normalized ζ (y*parity n (x:E n))=
    M2RealFIWard.normalized ζ ((x:E n)*y):=by
  simp only [M2RealFIWard.normalized,M2RealFIWard.canonical,fixed_kms]
/-- Flip only quantum sources, keeping all thermal transport parameters fixed. -/
def flipVar (n:ℕ):Vars n→A n:=Sum.elim (fun q=>MvPolynomial.X (.inl q)) (fun a=> -src a)
def flip (n:ℕ):A n→ₐ[ℝ] A n:=MvPolynomial.aeval (flipVar n)
lemma flip_src (a:Letter n):flip n (src a)= -src a:=by simp [flip,src,flipVar]
lemma flip_up (p:Pol n):flip n (up p)=up p:=by
  have h:(flip n).comp (up (n:=n))=up:=by apply MvPolynomial.algHom_ext;intro i;simp [flip,flipVar,up]
  exact DFunLike.congr_fun h p
lemma flip_sq (p:A n):flip n (flip n p)=p:=by
  have h:(flip n).comp (flip n)=AlgHom.id ℝ (A n):=by
    apply MvPolynomial.algHom_ext;intro s;rcases s with i|a <;>simp [flip,flipVar,src]
  exact DFunLike.congr_fun h p
lemma flip_ds (a:Letter n)(p:A n):flip n (ds a p)= -ds a (flip n p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [flip]
  | add x y h k=>simp [map_add,h,k,add_comm]
  | mul_X p j h=>
    rcases j with i|b
    · have e:ds a (MvPolynomial.X (.inl i))=0:=by simp [MvPolynomial.pderiv_X_of_ne]
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,map_mul,e,mul_zero,zero_add,h]
      simp [flip,flipVar,e,smul_eq_mul]
    · change flip n (ds a (p*src b))= -ds a (flip n (p*src b))
      rw [map_mul (flip n),flip_src,Derivation.leibniz,Derivation.leibniz]
      by_cases e:a=b
      · subst b;simp [smul_eq_mul,src_src,h,flip_src];ring
      · simp [smul_eq_mul,src_src,h,flip_src,e] <;>ring
lemma flip_L (a:Letter n)(p:A n):flip n (L a p)= -L a (flip n p):=by
  simp [L,flip_src,flip_up,flip_ds,add_comm]
lemma flip_word (w:List (Letter n))(p:A n):flip n (rep (mon w) p)=rep (parity n (mon w)) (flip n p):=by
  induction w generalizing p with
  | nil=>change flip n (rep (1:E n) p)=rep (parity n (1:E n)) _;simp
  | cons a w ih=>
    rw [mon_cons,map_mul (parity n),map_mul rep,map_mul rep,rep_gen]
    have e:parity n (gen a)= -gen a:=by simpa [gen] using parity_mon [a]
    rw [e,map_neg rep,Module.End.mul_apply,Module.End.mul_apply,LinearMap.neg_apply,rep_gen];change flip n (L a (rep (mon w) p))= -L a (rep (parity n (mon w)) (flip n p))
    rw [flip_L,ih]
lemma flip_rep (x:E n)(p:A n):flip n (rep x p)=rep (parity n x) (flip n p):=by
  induction x using MonoidAlgebra.induction_on with
  | of w=>exact flip_word w.toList p
  | add a b ha hb=>simp [map_add,ha,hb]
  | smul r a ha=>simp [map_smul,ha]
lemma parity_rep {x y:E n}(h:rep x=rep y):rep (parity n x)=rep (parity n y):=by
  apply LinearMap.ext;intro p
  rw [←flip_sq p,←flip_rep,←flip_rep,h]
lemma parity_gen (a:Letter n):parity n (gen a)= -gen a:=by simpa [gen] using parity_mon [a]
lemma parity_mu (i j:Fin n):parity n (mu i j)=mu i j:=by simp [mu,parity_gen]
theorem parity_gauge (x:gauge n):parity n (x:E n)∈gauge n:=by
  rw [gauge_iff];intro i j
  have c:rep (mu i j*(x:E n))=rep ((x:E n)*mu i j):=by simpa [map_mul] using (sub_eq_zero.mp ((gauge_iff _).mp x.property i j))
  have h:=parity_rep c
  simp only [map_mul,parity_mu] at h
  exact sub_eq_zero.mpr h
#print axioms actual
#print axioms parity_gauge
def theta (n:ℕ):gauge n→ₐ[ℝ]gauge n:=((parity n).comp (gauge n).val).codRestrict _ (parity_gauge (n:=n))
lemma theta_val (a:gauge n):((theta n a):E n)=parity n (a:E n):=rfl
lemma parity_sq (a:E n):parity n (parity n a)=a:=by
  induction a using MonoidAlgebra.induction_on with
  | of w=>change parity n (parity n (mon w.toList))=_;rw [parity_mon,map_smul,parity_mon,smul_smul,←mul_pow];simp;rfl
  | add a b h k=>simp [map_add,h,k]
  | smul r a h=>simp [map_smul,h]
theorem theta_sq (a:gauge n):theta n (theta n a)=a:=Subtype.ext (parity_sq _)
def parityTest (B:M2NonabelianWard.Test n):M2NonabelianWard.Test n:=fun i j=>parity n (B i j)
lemma parity_cov {B:M2NonabelianWard.Test n}(b:Cov B):Cov (parityTest B):=by
  intro i j k l
  have h:rep (mu i j*B k l-B k l*mu i j)=rep ((2:ℝ) • ((if i=l then B k j else 0)-(if j=k then B i l else 0))):=by
    simpa only [map_smul,map_sub,apply_ite rep,map_zero] using b i j k l
  have q:=parity_rep h
  simpa only [map_mul (parity n),map_sub (parity n),map_smul (parity n),apply_ite (parity n),parity_mu,map_zero,
    map_smul rep,map_sub rep,apply_ite rep,parityTest] using q
lemma parity_constraint (B:M2NonabelianWard.Test n):parity n (constraint B)=constraint (parityTest B):=by
  simp [constraint_parts,parityTest,map_sum,parity_mu]
lemma theta_rel {B:M2NonabelianWard.Test n}(b:Cov B):theta n (rel b)=rel (parity_cov b):=Subtype.ext (parity_constraint B)
lemma preserves_ideal (n:ℕ):ideal n≤(TwoSidedIdeal.comap (theta n).toRingHom) (ideal n):=by
  apply TwoSidedIdeal.span_le.mpr;intro x h;change theta n x∈ideal n;apply TwoSidedIdeal.subset_span
  rcases h with k | ⟨B,b,rfl⟩
  · left;have e:rep (x:E n)=rep (0:E n):=k.trans (map_zero rep).symm
    change rep (parity n (x:E n))=0;rw [parity_rep e,map_zero,map_zero]
  · right;exact ⟨parityTest B,parity_cov b,theta_rel b⟩
def thetaQ (n:ℕ):Quot n→Quot n:=Quotient.map (theta n) (by
  intro x y h;apply ((ideal n).rel_iff _ _).mpr
  rw [←map_sub];exact preserves_ideal n (((ideal n).rel_iff _ _).mp h))
lemma thetaQ_proj (x:gauge n):thetaQ n (proj n x)=proj n (theta n x):=rfl
theorem thetaQ_sq (x:Quot n):thetaQ n (thetaQ n x)=x:=by
  refine Quotient.inductionOn x ?_;intro x
  change thetaQ n (thetaQ n (proj n x))=proj n x;rw [thetaQ_proj,thetaQ_proj,theta_sq]
theorem thetaQ_mul (x y:Quot n):thetaQ n (x*y)=thetaQ n x*thetaQ n y:=by
  refine Quotient.inductionOn₂ x y ?_;intro a b
  change thetaQ n (proj n a*proj n b)=thetaQ n (proj n a)*thetaQ n (proj n b)
  rw [←map_mul,thetaQ_proj,thetaQ_proj,thetaQ_proj,map_mul,map_mul]
theorem massless (x:gauge n)(y:E n):state n (y*parity n (x:E n))=state n ((x:E n)*y):=by
  change (∫z:Cfg n,QuantumGas.minor 1 z*atPoint (M2AllRankMomentMap.half z) (val (y*parity n (x:E n))))/
    M2MatrixWard.den n=(∫z:Cfg n,QuantumGas.minor 1 z*atPoint (M2AllRankMomentMap.half z) (val ((x:E n)*y)))/M2MatrixWard.den n
  simp only [fixed_kms]
theorem quotient_trace (x y:Quot n):expectation n (x*y)=expectation n (y*thetaQ n x):=by
  refine Quotient.inductionOn₂ x y ?_;intro a b
  change expectation n (proj n a*proj n b)=expectation n (proj n b*thetaQ n (proj n a))
  rw [thetaQ_proj,←map_mul,←map_mul,descends,descends];exact (massless a (b:E n)).symm
#print axioms thetaQ_sq
#print axioms quotient_trace

end
end AdS4CFT3.M2TwistedTrace
