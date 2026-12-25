import AdS4CFT3.M2TensorSector
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
/-! # The spherical rank-one rational Cherednik algebra of the interacting two-M2 plane
We use [y,x]=1−2c s and sxs=−x, sys=−y. Even/odd monomial subsequences
give a 2×2 difference-operator realization, including both corners of the reflection.
Compare Etingof–Ma, arXiv:1001.0432 (Dunkl realization) and
Beem–Peelaers–Rastelli, arXiv:1601.05378 §5 (protected A₁ quantizations). -/
namespace AdS4CFT3.M2Dunkl
noncomputable section
open MesonShiftTrace Polynomial Matrix
open scoped Polynomial BigOperators
abbrev M:=Matrix (Fin 2) (Fin 2) Ops
abbrev sc (r:ℝ):Ops:=algebraMap ℝ Ops r
lemma sc_eq (r:ℝ):sc r=term 0 (C r):=scalar_term r
def par (c:ℝ):ℝ:=c+1/2
def h₀ (c:ℝ):ℝ:=1/2-c
/-- On the even coefficient row indexed by j, H=2j+h₀; the odd incoming
power x^(2j+1) is lowered with coefficient 2j+1−2c. -/
def a (c:ℝ):Ops:=term 0 (X+C (h₀ c))
/-- Even incoming x^(2j+2) is lowered with coefficient 2j+2. -/
def b (c:ℝ):Ops:=term 1 (X+C (3/2+c))
def x:M:=!![0,E;1,0]
def y (c:ℝ):M:=!![0,a c;b c,0]
def refl:M:=!![1,0;0,-1]
def idem:M:=!![1,0;0,0]
def diag (u v:Ops):M:=!![u,0;0,v]
lemma a_eq (c:ℝ):a c=H+sc (h₀ c):=by rw [H,sc_eq,term_add];rfl
lemma eb (c:ℝ):E*b c=H-sc (h₀ c):=by
  rw [E,b,term_mul,H,sc_eq,term_sub];apply congrArg (term 0);apply Polynomial.funext;intro z;simp [translate,h₀,eval_comp];ring
lemma be (c:ℝ):b c*E=H+sc (3/2+c):=by
  rw [E,b,term_mul,H,sc_eq,term_add];simp [translate]
lemma scaled_term (r:ℝ) (d:ℤ) (p:ℝ[X]):r • term d p=term d (C r*p):=by
  rw [term,SkewMonoidAlgebra.smul_single,Polynomial.smul_eq_C_mul];rfl
lemma ab (c:ℝ):a c*b c=(-4:ℝ) • F (par c):=by
  rw [a,b,term_mul,F,scaled_term];apply congrArg (term 1);apply Polynomial.funext;intro z
  simp [par,h₀,quad,MesonTraceAlgebra.minus,translate,eval_comp];ring
lemma ae (c:ℝ):a c-E*b c=sc (1-2*c):=by
  rw [a_eq,eb,show H+sc (h₀ c)-(H-sc (h₀ c))=sc (h₀ c)+sc (h₀ c) by abel,←map_add]
  congr 1;unfold h₀;ring
lemma ba (c:ℝ):b c*E-a c=sc (1+2*c):=by
  rw [be,a_eq,show H+sc (3/2+c)-(H+sc (h₀ c))=sc (3/2+c)-sc (h₀ c) by abel,←map_sub]
  congr 1;unfold h₀;ring
lemma neg_one_l (v:Ops):(-1:Ops)*v= -v:=neg_one_mul v
lemma neg_one_r (v:Ops):v*(-1:Ops)= -v:=mul_neg_one v
theorem reflection (c:ℝ):refl^2=1 ∧ refl*x= -x*refl ∧ refl*y c= -y c*refl:=by
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [refl,x,y,Matrix.mul_apply,Fin.sum_univ_two,pow_two,neg_one_l,neg_one_r]
theorem dunkl_relation (c:ℝ):y c*x-x*y c=diag (sc (1-2*c)) (sc (1+2*c)):=by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;>
    simp [diag,x,y,Matrix.mul_apply,Fin.sum_univ_two,ae,ba]
inductive L | X | Y | S
def op (c:ℝ):L→M | .X=>x | .Y=>y c | .S=>refl
def dunkl (c:ℝ):Subalgebra ℝ M:=Algebra.adjoin ℝ (Set.range (op c))
lemma gen_mem (c:ℝ) (l:L):op c l∈dunkl c:=Algebra.subset_adjoin (Set.mem_range_self _)
lemma idem_eq:idem=(1/2:ℝ) • ((1:M)+refl):=by
  have h:(2:ℝ) • idem=(1:M)+refl:=by
    apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp [idem,refl,two_smul]
  rw [←h,smul_smul];norm_num
lemma idem_mem (c:ℝ):idem∈dunkl c:=by
  rw [idem_eq];exact (dunkl c).smul_mem ((dunkl c).add_mem (dunkl c).one_mem (gen_mem c .S)) _
lemma compress (u v:M):(u*idem*v) 0 0=u 0 0*v 0 0:=by simp [Matrix.mul_apply,idem,Fin.sum_univ_two]
/-- Actual even corner; an element is the 00-entry of an operator in H_c. Multiplication
is a corner product, which is why the projection e must be inserted. -/
def spherical (c:ℝ):Subalgebra ℝ Ops where
  carrier:={v|∃u∈dunkl c,u 0 0=v}
  zero_mem':=⟨0,(dunkl c).zero_mem,rfl⟩
  one_mem':=⟨1,(dunkl c).one_mem,by simp⟩
  add_mem' :=by rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩;exact ⟨A+B,(dunkl c).add_mem hA hB,rfl⟩
  mul_mem' :=by rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩;exact ⟨A*idem*B,(dunkl c).mul_mem ((dunkl c).mul_mem hA (idem_mem c)) hB,compress A B⟩
  algebraMap_mem' r:=⟨algebraMap ℝ M r,(dunkl c).algebraMap_mem r,by simp [Algebra.algebraMap_eq_smul_one]⟩
abbrev P (c:ℝ):=physical (par c)
lemma h_mem (c:ℝ):H∈P c:=(physicalGen (par c) .h).property
lemma e_mem (c:ℝ):E∈P c:=(physicalGen (par c) .e).property
lemma f_mem (c:ℝ):F (par c)∈P c:=(physicalGen (par c) .f).property
lemma a_mem (c:ℝ):a c∈P c:=by rw [a_eq];exact (P c).add_mem (h_mem c) ((P c).algebraMap_mem _)
lemma eb_mem (c:ℝ):E*b c∈P c:=by rw [eb];exact (P c).sub_mem (h_mem c) ((P c).algebraMap_mem _)
lemma ab_mem (c:ℝ):a c*b c∈P c:=by rw [ab];exact (P c).smul_mem (f_mem c) _
/-- Track all even-to-even paths including those temporarily visiting the odd
block. Keeping the two possible off-diagonal returns is essential at eHe. -/
def work (c:ℝ):Submodule ℝ (Fin 2→Ops) where
  carrier:={v|v 0∈P c ∧ E*v 1∈P c ∧ a c*v 1∈P c}
  zero_mem':=by simp
  add_mem' :=by rintro u v ⟨h,j,k⟩ ⟨h',j',k'⟩;simp only [Set.mem_setOf_eq,Pi.add_apply,mul_add];exact
    ⟨(P c).add_mem h h',(P c).add_mem j j',(P c).add_mem k k'⟩
  smul_mem' :=by rintro r v ⟨h,j,k⟩;simp only [Set.mem_setOf_eq,Pi.smul_apply,mul_smul_comm];exact
    ⟨(P c).smul_mem h r,(P c).smul_mem j r,(P c).smul_mem k r⟩
lemma stable_gen (c:ℝ) (g:L) (v:Fin 2→Ops) (hv:v∈work c):(op c g)*ᵥ v∈work c:=by
  obtain ⟨h,j,k⟩:=hv
  change _∈P c ∧ E*_∈P c ∧ a c*_∈P c
  cases g <;> simp [op,x,y,refl,Matrix.mulVec,dotProduct,Fin.sum_univ_two,neg_one_l,neg_one_r,neg_mul,mul_neg,←mul_assoc]
  · exact ⟨j,(P c).mul_mem (e_mem c) h,(P c).mul_mem (a_mem c) h⟩
  · exact ⟨k,(P c).mul_mem (eb_mem c) h,(P c).mul_mem (ab_mem c) h⟩
  · exact ⟨h,by rw [mul_neg E (v 1)];exact (P c).neg_mem j,by rw [mul_neg (a c) (v 1)];exact (P c).neg_mem k⟩
lemma stable (c:ℝ) {A:M} (h:A∈dunkl c):∀v∈work c,A*ᵥv∈work c:=by
  induction h using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨g,rfl⟩:=hx;exact stable_gen c g
  | algebraMap r=>intro v hv;rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec];exact (work c).smul_mem r hv
  | add A B _ _ hA hB=>intro v hv;rw [Matrix.add_mulVec];exact (work c).add_mem (hA v hv) (hB v hv)
  | mul A B _ _ hA hB=>intro v hv;rw [←Matrix.mulVec_mulVec];exact hA _ (hB v hv)
theorem spherical_le (c:ℝ):spherical c≤P c:=by
  rintro _ ⟨A,hA,rfl⟩
  have hv:(![1,0]:Fin 2→Ops)∈work c:=by change _∈P c ∧ _∈P c ∧ _∈P c;simp
  have h:=stable c hA _ hv
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h.1
theorem physical_le (c:ℝ):P c≤spherical c:=by
  have he:E∈spherical c:=⟨x*x,(dunkl c).mul_mem (gen_mem c .X) (gen_mem c .X),by simp [x,Matrix.mul_apply,Fin.sum_univ_two]⟩
  have ha:a c∈spherical c:=⟨y c*x,(dunkl c).mul_mem (gen_mem c .Y) (gen_mem c .X),by simp [x,y,Matrix.mul_apply,Fin.sum_univ_two]⟩
  have hF:a c*b c∈spherical c:=⟨y c*y c,(dunkl c).mul_mem (gen_mem c .Y) (gen_mem c .Y),by simp [y,Matrix.mul_apply,Fin.sum_univ_two]⟩
  have hf: F (par c)∈spherical c:=by
    have hh:=(spherical c).smul_mem hF (-1/4:ℝ);rw [ab,smul_smul] at hh;norm_num at hh;exact hh
  have hh:H∈spherical c:=by
    have zz:=(spherical c).sub_mem ha ((spherical c).algebraMap_mem (h₀ c));rw [a_eq] at zz
    simpa only [add_sub_cancel_right] using zz
  apply Algebra.adjoin_le;rintro _ ⟨g,rfl⟩;cases g with
  | h=>exact hh
  | e=>exact he
  | f=>exact hf
theorem spherical_eq (c:ℝ):spherical c=physical (par c):=le_antisymm (spherical_le c) (physical_le c)
theorem selected (c:ℝ): (par c)^2-1= -1 ↔ c= -1/2:=by unfold par;constructor <;> intro h <;> nlinarith [sq_nonneg (c+1/2)]
theorem naive_free : (par 0)^2-1= -3/4 ∧ (par 0)^2-1≠ -1:=by norm_num [par]
theorem critical : spherical (-1/2)=physical 0:=by rw [spherical_eq];norm_num [par]
abbrev Seq:=ℤ→ℝ
abbrev EndSeq:=Module.End ℝ Seq
def hval (t:ℝ) (j:ℤ):ℝ:=2*(j:ℝ)+t
def diagonal (t:ℝ):ℝ[X]→ₐ[ℝ]EndSeq where
  toFun p:=MesonReduction.weighted (fun j:ℤ=>p.eval (hval t j)) id
  map_one':=by apply LinearMap.ext;intro f;funext j;simp [MesonReduction.weighted]
  map_zero':=by apply LinearMap.ext;intro f;funext j;simp [MesonReduction.weighted]
  map_mul' p q:=by apply LinearMap.ext;intro f;funext j;simp [MesonReduction.weighted,Module.End.mul_apply,mul_assoc]
  map_add' p q:=by apply LinearMap.ext;intro f;funext j;simp [MesonReduction.weighted,add_mul]
  commutes' r:=by apply LinearMap.ext;intro f;funext j;change (C r).eval _*f j=r*(f j);simp
def shift : Shifts→*EndSeq where
  toFun d:=MesonReduction.weighted (fun _:ℤ=>1) (fun j=>j+degreeZ d)
  map_one':=by apply LinearMap.ext;intro f;funext j;change 1*f (j+0)=f j;simp
  map_mul' u v:=by apply LinearMap.ext;intro f;funext j
                   change 1*f (j+(degreeZ u+degreeZ v))=1*(1*f (j+degreeZ u+degreeZ v));simp [add_assoc]
def linearize (t:ℝ):Ops→ₐ[ℝ]EndSeq:=
  SkewMonoidAlgebra.liftNCAlgHom (diagonal t) shift (by
    intro p d;apply LinearMap.ext;intro f;funext j
    change (translate (degreeZ d) p).eval (hval t j)*(1*f (j+degreeZ d))=
      1*(p.eval (hval t (j+degreeZ d))*f (j+degreeZ d))
    simp [translate,eval_comp,hval,Int.cast_add];ring_nf <;> simp)
lemma linear_term (t:ℝ) (d:ℤ) (p:ℝ[X]) (f:Seq) (j:ℤ):
    linearize t (term d p) f j=p.eval (hval t j)*f (j+d):=by
  change (SkewMonoidAlgebra.liftNC (diagonal t).toRingHom.toAddMonoidHom shift
    (SkewMonoidAlgebra.single (liftZ d) p)) f j=_
  rw [SkewMonoidAlgebra.liftNC_single];change p.eval _*(1*f (j+d))=_;rw [one_mul]
def mon (k:ℤ):Seq:=fun j=>if j=k then 1 else 0
lemma probe (t:ℝ) (u:Ops) (d j:ℤ):
    linearize t u (mon (j+d)) j=(u.coeff (liftZ d)).eval (hval t j):=by
  induction u using SkewMonoidAlgebra.induction_on with
  | zero=>simp
  | add u v hu hv=>simp only [map_add,LinearMap.add_apply,Pi.add_apply,SkewMonoidAlgebra.coeff_add,Finsupp.add_apply,eval_add,hu,hv]
  | single g p=>
    change linearize t (term (degreeZ g) p) _ _=_
    rw [linear_term,SkewMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases hg:g=liftZ d
    · subst g;simp only [mon,show degreeZ (liftZ d)=d from rfl,if_pos rfl,if_true,mul_one]
    · have hh:degreeZ g≠d:=fun h=>hg (congrArg liftZ h)
      simp [mon,hg,Ne.symm hg,hh]
/-- Distinct finite-shift polynomial operators are distinguished even when tested
only on nonnegative monomial powers and only at nonnegative output rows. -/
theorem faithful_on_polynomials (t:ℝ) {u v:Ops}
    (he:∀i j:ℕ,linearize t u (mon (j:ℤ)) (i:ℤ)=linearize t v (mon (j:ℤ)) (i:ℤ)):u=v:=by
  apply SkewMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro g
  let d:=degreeZ g
  let off:=d.natAbs
  let ξ (m:ℕ):ℝ:=hval t ((m+off:ℕ):ℤ)
  have inj:Function.Injective ξ:=by intro a b h;dsimp [ξ,hval] at h;push_cast at h;exact_mod_cast (show (a:ℝ)=(b:ℝ) by linarith)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨m,rfl⟩
  let row:ℤ:=((m+off:ℕ):ℤ)
  have hn: -((off:ℕ):ℤ)≤d:=by change -((d.natAbs:ℕ):ℤ)≤d;rw [Int.natCast_natAbs];exact neg_abs_le _
  have non:0≤row+d:=by change 0≤((m+off:ℕ):ℤ)+d;push_cast;omega
  have hz:(Int.toNat (row+d):ℤ)=row+d:=Int.toNat_of_nonneg non
  have hh:=he (m+off) (row+d).toNat
  change linearize t u (mon ((row+d).toNat:ℤ)) row=linearize t v (mon ((row+d).toNat:ℤ)) row at hh
  rw [hz,probe,probe] at hh;exact hh
/-- Split a Laurent polynomial into its even and odd coefficient sequences. -/
def ket (p:Fin 2) (k:ℤ):Fin 2→Seq:=fun i=>if i=p then mon k else 0
def act (t:ℝ) (u:M) (f:Fin 2→Seq):Fin 2→Seq:=fun i=>∑j,linearize t (u i j) (f j)
theorem act_mul (t:ℝ) (A B:M) (f:Fin 2→Seq):
    act t (A*B) f=act t A (act t B f):=by
  funext i;simp only [act,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply];abel
lemma act_basis (t:ℝ) (A:M) (p i:Fin 2) (k j:ℤ):
    act t A (ket p k) i j=linearize t (A i p) (mon k) j:=by
  change (∑s:Fin 2,linearize t (A i s) (if s=p then mon k else 0)) j=_
  rw [Finset.sum_eq_single p]
  · simp
  · intro s _ hs;simp [hs]
  · simp
theorem polynomial_test (t:ℝ) {A B:M}
    (h:∀p i:Fin 2,∀k j:ℕ,act t A (ket p k) i j=act t B (ket p k) i j):A=B:=by
  apply Matrix.ext;intro i p;apply faithful_on_polynomials;intro j k;simpa only [act_basis] using h p i k j
lemma ket_apply (p i:Fin 2) (k j:ℤ):ket p k i j=if i=p ∧ j=k then 1 else 0:=by
  by_cases hi:i=p <;> simp [ket,mon,hi]
lemma position_even (t:ℝ) (k:ℤ):act t x (ket 0 k)=ket 1 k:=by
  funext i j;rw [act_basis,ket_apply];fin_cases i <;> simp [x,mon]
lemma position_odd (t:ℝ) (k:ℤ):act t x (ket 1 k)=ket 0 (k+1):=by
  funext i j;rw [act_basis,ket_apply];fin_cases i <;> simp [x,E,linear_term,mon]
  by_cases p:j + -1 = k
  · exact (if_pos p).trans (if_pos (show j=k+1 by omega)).symm
  · exact (if_neg p).trans (if_neg (show j≠k+1 by omega)).symm
lemma derivative_even (c:ℝ) (k:ℤ):act (h₀ c) (y c) (ket 0 k)=(2*(k:ℝ)) • ket 1 (k-1):=by
  funext i j;rw [act_basis];simp only [Pi.smul_apply,smul_eq_mul,ket_apply]
  fin_cases i <;> simp [y,b,linear_term,mon,hval,h₀]
  by_cases hz:j+1=k
  · subst k;simp [Int.cast_add];ring
  · simp [hz,show j≠k-1 by omega]
lemma derivative_odd (c:ℝ) (k:ℤ):
    act (h₀ c) (y c) (ket 1 k)=(2*(k:ℝ)+1-2*c) • ket 0 k:=by
  funext i j;rw [act_basis];simp only [Pi.smul_apply,smul_eq_mul,ket_apply]
  fin_cases i <;> simp [y,a,linear_term,mon,hval,h₀]
  by_cases hz:j=k <;> simp [hz] <;> ring
lemma reflection_even (t:ℝ) (k:ℤ):act t refl (ket 0 k)=ket 0 k:=by
  funext i j;rw [act_basis,ket_apply];fin_cases i <;> simp [refl,mon]
lemma reflection_odd (t:ℝ) (k:ℤ):act t refl (ket 1 k)= -ket 1 k:=by
  funext i j;rw [act_basis];simp only [Pi.neg_apply,ket_apply];fin_cases i <;> simp [refl,mon]
open scoped TensorProduct
def physical_equiv :
    (M2TensorSector.Words ⧸ M2TensorSector.nullIdeal)≃ₐ[ℝ]
      M2TensorSector.A ⊗[ℝ] (spherical (-1/2)) :=
  M2TensorSector.microscopicQuotient.trans (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R:=ℝ) (A₁:=M2TensorSector.A)) (Subalgebra.equivOfEq _ _ critical.symm))
def ee:Ops:=(x^2) 0 0
def ff (c:ℝ):Ops:=(-1/4:ℝ) • (y c^2) 0 0
def hh (c:ℝ):Ops:=(1/2:ℝ) • (x*y c+y c*x) 0 0
lemma ee_value:ee=E:=by simp [ee,x,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
lemma ff_value (c:ℝ):ff c=F (par c):=by
  simp only [ff,pow_two,Matrix.mul_apply,Fin.sum_univ_two,y]
  change (-1/4:ℝ) • (0*0+a c*b c)=F (par c)
  rw [zero_mul,zero_add,ab,smul_smul];norm_num
lemma hh_value (c:ℝ):hh c=H:=by
  change (1/2:ℝ) • ((x*y c) 0 0+(y c*x) 0 0)=H
  simp only [Matrix.mul_apply,Fin.sum_univ_two,x,y]
  change (1/2:ℝ) • (0*0+E*b c+(0*0+a c*1))=H
  rw [zero_mul,zero_add,zero_add,mul_one,eb,a_eq]
  have h:H-sc (h₀ c)+(H+sc (h₀ c))=(2:ℝ) • H:=by rw [two_smul];abel
  rw [h,smul_smul];norm_num
/-- The Casimir is computed from the quadratic Dunkl generators themselves, at
the same normalization as the one extracted from the microscopic matrix ensemble. -/
theorem actual_casimir (c:ℝ):
    hh c^2+2*hh c+4*(ff c*ee)=sc ((c+1/2)^2-1):=by
  rw [hh_value,ff_value,ee_value];exact MesonShiftTrace.central (par c)
theorem parameter_iff (c:ℝ):
    hh c^2+2*hh c+4*(ff c*ee)=sc (-1) ↔ c= -1/2:=by
  rw [actual_casimir]
  exact (RingHom.injective (algebraMap ℝ Ops)).eq_iff.trans (selected c)
#print axioms polynomial_test
#print axioms spherical_eq
#print axioms parameter_iff
#print axioms physical_equiv
end
end AdS4CFT3.M2Dunkl
