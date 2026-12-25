import AdS4CFT3.M2MatrixWard
import Mathlib.Data.Finsupp.Multiset
/-! # Physical non-null primitive for three M2 branes
Strict positivity of an actual ordered two-site norm will be derived from the
microscopic gap-dependent adjoint Wick operator, not imposed as unitarity. -/
namespace AdS4CFT3.M2CubicPrimitive
noncomputable section
open M2MatrixWard GaussianWickQuadratic MvPolynomial Finset
open scoped BigOperators
variable {N:ℕ}
abbrev P (N:ℕ):=MvPolynomial (Color N) ℝ
abbrev Index (N:ℕ):=Color N→₀ℕ
def up (a:Color N):Field N:=field (1,0) a
def dn (a:Color N):Field N:=field (0,1) a.swap
def key (a:Color N):Slot N:=(a.swap,1)
def includeY:P N→ₐ[ℝ]S N:=rename key
def projectVar (v:Slot N):P N:=if v.2=1 then X v.1.swap else 0
def project:S N→ₐ[ℝ]P N:=aeval projectVar
lemma project_include (f:P N):project (includeY f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [project,includeY]
  | add f g ih jh=>simp [ih,jh]
  | mul_X f a h=>simp [project,includeY,key,projectVar] at h ⊢;rw [h]
lemma d_free (a:Color N) (f:P N):pderiv (a,0) (includeY f)=0:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [includeY]
  | add f g ih jh=>simp [ih,jh]
  | mul_X f b ih=>simp [includeY,key,Derivation.leibniz,pderiv_X,Pi.single_apply] at ih ⊢;simp [ih]
lemma down_in (z:Config N) (a:Color N) (f:P N):
    left z (dn a) (includeY f)=includeY (X a*f):=by
  have hz:pderiv (a,0) ((rename key) f)=0:=d_free a f
  simp [left_apply,Q,D_apply,dn,field,key,map_mul,hz,includeY,Prod.swap] 
lemma partial_proj (a:Color N) (f:S N):
    project (pderiv (key a) f)=pderiv a (project f):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [project]
  | add f g hf hg=>simp [hf,hg]
  | mul_X f v ih=>
    simp only [map_mul,Derivation.leibniz,map_add,smul_eq_mul,ih]
    have keyVar:project (X v)=projectVar v:=aeval_X _ _
    rw [keyVar]
    rcases v with ⟨b,j⟩;fin_cases j <;> by_cases ha:b.1=a.2 <;> by_cases hb:b.2=a.1 <;>
      simp [projectVar,key,pderiv_X,Pi.single_apply,apply_ite,Prod.ext_iff,ha,hb]
lemma up_out (z:Config N) (a:Color N) (f:S N):project (left z (up a) f)=
    C (K z (up a))*pderiv a (project f):=by
  simp only [left_apply,Q,D_apply,up,field]
  simp only [map_zero,map_one,mul_one,mul_zero,zero_mul,one_mul,add_zero,sub_zero,map_add,map_mul]
  change project (X (a,(0:Fin 2)))*project f+project (C (K z (up a)))*project (pderiv (key a) f)=_
  rw [partial_proj];simp [project,projectVar,up,field]
lemma constant_proj (f:S N):constantCoeff (project f)=constantCoeff f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp [project]
  | add f g hf hg=>simp [hf,hg]
  | mul_X f v _=>
    simp [project,projectVar,apply_ite]
def lower (z:Config N):List (Color N)→P N→P N
  | [],p=>p | a::l,p=>C (K z (up a))*pderiv a (lower z l p)
lemma lower_append (z:Config N) (s t:List (Color N)) (p:P N):
    lower z (s++t) p=lower z s (lower z t p):=by induction s <;> simp only [List.nil_append,List.cons_append,lower, *]
lemma up_list (z:Config N) (u:List (Color N)) (f:S N):
    project ((wop z (u.map up)) f)=lower z u (project f):=by
  induction u with
  | nil=>rfl
  | cons a u ih=>simp only [List.map_cons,wop_cons,Module.End.mul_apply,up_out,ih,lower]
lemma down_list (z:Config N) (u:List (Color N)):
    vac z (u.map dn)=includeY (word u):=by
  induction u with
  | nil=>simp [vac_nil,word]
  | cons a u ih=>rw [List.map_cons,vac_cons,ih,down_in];rfl
theorem fixed_word (z:Config N) (s t:List (Color N)):
    micro z (s.map up++t.map dn)=constantCoeff (lower z s (word t)):=by
  rw [microscopic_wick,value,vac,wop_append,Module.End.mul_apply,←constant_proj,up_list]
  change constantCoeff (lower z s (project (vac z (t.map dn))))=_
  rw [down_list,project_include]
def ex (w:List (Color N)):Index N:=Multiset.toFinsupp (w:Multiset (Color N))
def spine (e:Index N):List (Color N):=e.toMultiset.toList
lemma ex_spine (e:Index N):ex (spine e)=e:=by simp [ex,spine]
lemma ex_nil:ex (N:=N) []=0:=rfl
lemma ex_cons (a:Color N) (w:List (Color N)):ex (a::w)=Finsupp.single a 1+ex w:=by
  change Multiset.toFinsupp ({a}+(w:Multiset _))=_;rw [map_add,Multiset.toFinsupp_singleton];rfl
lemma ex_append (s t:List (Color N)):ex (s++t)=ex s+ex t:=by exact Multiset.toFinsupp_add (s:Multiset (Color N)) (t:Multiset (Color N))
lemma word_mono (w:List (Color N)):word w=monomial (ex w) (1:ℝ):=by
  induction w with
  | nil=>simp [ex_nil,word]
  | cons a w ih=>
    change X a*word w=_
    rw [ih,X,monomial_mul_monomial,ex_cons,mul_one]
def mass (z:Config N) (e:Index N):ℝ:=∏a:Color N,(((e a).factorial:ℝ)*(K z (up a))^(e a))
lemma K_positive (z:Config N) (a:Color N):0<K z (up a):=by
  unfold K M2RankTwoMoments.H
  have h:=abs_lt.mp (Real.abs_tanh_lt_one (Real.pi*(z (up a).i-z (up a).j)));linarith [h.1]
lemma mass_pos (z:Config N) (e:Index N):0<mass z e:=Finset.prod_pos fun i _=>mul_pos (by positivity) (pow_pos (K_positive _ _) _)
lemma mass_zero (z:Config N):mass z 0=1:=by simp [mass]
lemma mass_step (z:Config N) (e:Index N) (a:Color N):
    mass z (e+Finsupp.single a 1)=mass z e*((e a:ℝ)+1)*K z (up a):=by
  classical
  let f (e:Index N) (c:Color N):ℝ:=((e c).factorial:ℝ)*(K z (up c))^(e c)
  change (∏c,f (e+Finsupp.single a 1) c)=(∏c,f e c)*_*_
  rw [←mul_prod_erase univ _ (mem_univ a),←mul_prod_erase univ (f e) (mem_univ a)]
  have tail:(∏c∈univ.erase a,f (e+Finsupp.single a 1) c)=∏c∈univ.erase a,f e c:=by
    apply prod_congr rfl;intro c hc;have hh:=ne_of_mem_erase hc
    simp [f,Finsupp.single_apply,hh,Ne.symm hh]
  rw [tail]
  simp [f,Nat.factorial_succ,pow_succ];ring
lemma lower_coeff (z:Config N) (w:List (Color N)) (f:P N):
    constantCoeff (lower z w f)=mass z (ex w)*f.coeff (ex w):=by
  induction w using List.reverseRecOn generalizing f with
  | nil=>simp [ex_nil,lower,mass_zero,constantCoeff_eq]
  | append_singleton u a ih=>
    rw [lower_append,ih,ex_append,ex_cons,ex_nil,add_zero,mass_step]
    simp only [lower,coeff_C_mul,coeff_pderiv];ring
theorem exact_pair (z:Config N) (s t:List (Color N)):
    micro z (s.map up++t.map dn)=if ex s=ex t then mass z (ex s) else 0:=by
  rw [fixed_word,lower_coeff,word_mono,coeff_monomial];split_ifs <;> simp_all
open MeasureTheory
/-- Expand the original polynomial observables into elementary ordered fields.
The second block reverses the two color indices, the real Hermitian pairing. -/
def pairedBC (f g:P N):BC N:=
  ∑e∈f.support,∑d∈g.support,(f.coeff e*g.coeff d) • wordBC ((spine e).map up++(spine d).map dn)
def paired (f g:P N):ℝ:=avg (pairedBC f g)
theorem microscopic_expansion (f g:P N):paired f g=
    ∑e∈f.support,∑d∈g.support,f.coeff e*g.coeff d*observed ((spine e).map up++(spine d).map dn):=by
  simp only [paired,pairedBC,map_sum,map_smul,smul_eq_mul,observed]
theorem fischer (z:Config N) (f g:P N):ev z (pairedBC f g)=
    ∑e∈f.support,f.coeff e*g.coeff e*mass z e:=by
  simp only [pairedBC,map_sum,map_smul,smul_eq_mul,ev_word,exact_pair,ex_spine]
  apply sum_congr rfl;intro e _
  rw [sum_eq_single e]
  · simp
  · intro d _ hn;simp [Ne.symm hn]
  · intro hn;simp [notMem_support_iff.mp hn]
theorem fixed_positive (z:Config N) {f:P N} (hf:f≠0):0<ev z (pairedBC f f):=by
  rw [fischer]
  have hx:f.support.Nonempty:=by simpa using hf
  obtain ⟨e,he⟩:=hx
  refine Finset.sum_pos' (fun a _=>mul_nonneg (mul_self_nonneg _) (mass_pos z a).le) ⟨e,he,?_⟩
  exact mul_pos (mul_self_pos.mpr (mem_support_iff.mp he)) (mass_pos _ _)
theorem integrated_positive {f:P N} (hf:f≠0):0<paired f f:=by
  change 0<(∫x:Config N,QuantumGas.minor 1 x*pairedBC f f (coord x))/den N
  apply div_pos _ (den_pos N)
  have hpos (z:Config N):0<pairedBC f f z:=fixed_positive z hf
  let test:Config N:=fun i=>(i.val:ℝ)
  have inject:Function.Injective test:=by intro i j h;apply Fin.ext;dsimp [test] at h;exact_mod_cast h
  have merr:0<QuantumGas.minor 1 test:=by rw [QuantumGas.minor_eq_boltzmann (by decide) inject];positivity
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((QuantumGas.continuous_minor (k:=1) (by decide)).mul ((pairedBC f f).continuous.comp cont_coord))
    (gap_integrable _) (fun x=>mul_nonneg (QuantumGas.minor_bounds (k:=1) (by decide) x).1 (hpos _).le)
    (mul_pos merr (hpos _)).ne'
/-- An observable in one elementary null polarization is invisible to all opposite-
polarization tests exactly when its ordinary commuting symbol vanishes. -/
theorem null_iff (p:P N):(∀q:P N,paired p q=0) ↔ p=0:=by
  constructor
  · intro h;by_contra hp;exact (integrated_positive hp).ne' (h p)
  · rintro rfl q;simp [paired,pairedBC]
abbrev Mat (n:ℕ) (R:Type*) :=Matrix (Fin n) (Fin n) R
def generic (n:ℕ):Mat n (P n):=fun i j=>X (i,j)
section Traces
variable {R T:Type*} [CommRing R] [Algebra ℝ R] [CommRing T] [Algebra ℝ T]
def strip (A:Mat N R):Mat N R:=A-((algebraMap ℝ R ((N:ℝ)⁻¹))*A.trace) • 1
def trPower (A:Mat N R) (k:ℕ):R:=((strip A)^k).trace
lemma map_strip (φ:R→ₐ[ℝ]T) (A:Mat N R):(strip A).map φ=strip (A.map φ):=by
  apply Matrix.ext;intro i j;by_cases hij:i=j <;>
    simp [strip,Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,hij,AddMonoidHom.map_trace φ]
lemma map_trPower (φ:R→ₐ[ℝ]T) (A:Mat N R) (k:ℕ):φ (trPower A k)=trPower (A.map φ) k:=by
  unfold trPower;rw [AddMonoidHom.map_trace]
  change (((strip A)^k).map φ.toRingHom).trace=_
  rw [Matrix.map_pow];change (( (strip A).map φ)^k).trace=_
  rw [map_strip]
lemma strip_tr (A:Mat N R) (hn:N≠0):(strip A).trace=0:=by
  have nz:(N:ℝ)≠0:=by exact_mod_cast hn
  have h:(algebraMap ℝ R ((N:ℝ)⁻¹))*(N:R)=1:=by
    rw [←map_natCast (algebraMap ℝ R) N,←map_mul,inv_mul_cancel₀ nz,map_one]
  rw [strip,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  linear_combination -A.trace*h
lemma transpose_strip (A:Mat N R):strip A.transpose=(strip A).transpose:=by
  simp [strip,Matrix.transpose_sub,Matrix.transpose_smul]
lemma transpose_power (A:Mat N R) (k:ℕ):trPower A.transpose k=trPower A k:=by
  rw [trPower,transpose_strip,←Matrix.transpose_pow,Matrix.trace_transpose];rfl
end Traces
def primitive (n:ℕ):P n:=trPower (generic n) 3
theorem primitive_transpose (n:ℕ):rename Prod.swap (primitive n)=primitive n:=by
  rw [primitive,map_trPower]
  have h:(generic n).map (rename Prod.swap)=(generic n).transpose:=by
    apply Matrix.ext;intro i j;simp [generic]
  rw [h,transpose_power]
lemma primitive_test (n:ℕ) (A:Mat n ℝ):aeval (fun a:Color n=>A a.1 a.2) (primitive n)=trPower A 3:=by
  rw [primitive,map_trPower];congr 1
  apply Matrix.ext;intro i j;simp [generic]
lemma cubic_two {R:Type*} [CommRing R] (A:Mat 2 R) (h:A.trace=0): (A^3).trace=0:=by
  rw [Matrix.trace_fin_two] at h
  have he:A 1 1= -A 0 0:=by linear_combination h
  rw [Matrix.trace_fin_two];simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,he];ring
theorem absent_two:primitive 2=0:=cubic_two _ (strip_tr _ (by decide))
def diagW (m:ℕ):Fin (m+3)→ℝ:=Fin.cons 1 (Fin.cons 1 (Fin.cons (-2) 0))
theorem witness (m:ℕ):aeval (fun a:Color (m+3)=>(Matrix.diagonal (diagW m)) a.1 a.2) (primitive (m+3))= -6:=by
  rw [primitive_test,trPower,strip,Matrix.trace_diagonal]
  have h:∑i,diagW m i=0:=by norm_num [diagW,Fin.sum_univ_succ]
  rw [h,mul_zero,zero_smul,sub_zero,Matrix.diagonal_pow,Matrix.trace_diagonal]
  norm_num [diagW,Fin.sum_univ_succ,Pi.pow_apply]
theorem exists_from_three (m:ℕ):primitive (m+3)≠0:=by
  intro h;have hh:=witness m;rw [h,map_zero] at hh;norm_num at hh
/-- The genuinely center-subtracted single-trace cubic vanishes identically at
rank two, whereas its normalized, physically integrated self-correlator is
strictly positive at all ranks N≥3, already at finite N=3. -/
theorem first_cubic:paired (primitive 2) (primitive 2)=0 ∧
    ∀m:ℕ,0<paired (primitive (m+3)) (primitive (m+3)):=by
  refine ⟨?_,fun m=>integrated_positive (exists_from_three m)⟩
  rw [absent_two];simp [paired,pairedBC]
lemma entry_hom (n:ℕ) (i j:Fin n):((strip (generic n)) i j).IsHomogeneous 1:=by
  have ht:((generic n).trace).IsHomogeneous 1:=by
    apply IsHomogeneous.sum;intro i _;exact isHomogeneous_X ℝ (i,i)
  have hC:((C ((n:ℝ)⁻¹))*(generic n).trace).IsHomogeneous 1:=ht.C_mul _
  by_cases he:i=j
  · subst j;change ((generic n) i i - _*_).IsHomogeneous 1
    rw [Matrix.one_apply_eq,mul_one];exact (isHomogeneous_X ℝ _).sub hC
  · change ((generic n) i j - _*_).IsHomogeneous 1
    rw [Matrix.one_apply_ne he,mul_zero,sub_zero];exact isHomogeneous_X ℝ _
lemma pow_hom (n k:ℕ) (i j:Fin n):((strip (generic n)^k) i j).IsHomogeneous k:=by
  induction k generalizing i j with
  | zero=>rw [pow_zero,Matrix.one_apply];split_ifs
          · exact isHomogeneous_one (Color n) ℝ
          · exact isHomogeneous_zero (Color n) ℝ _
  | succ k ih=>rw [pow_succ,Matrix.mul_apply];apply IsHomogeneous.sum;intro c _
               exact (ih i c).mul (entry_hom _ c j)
lemma cubic_hom (n:ℕ):(primitive n).IsHomogeneous 3:=by
  apply IsHomogeneous.sum;intro i _;exact pow_hom n 3 i i
lemma spine_len (e:Index N):(spine e).length=e.degree:=by
  rw [spine,Multiset.length_toList,Finsupp.card_toMultiset];rfl
def W (z:Config N) (p:P N):Op N:=∑e∈p.support,p.coeff e • wop z ((spine e).map up)
def cartan (z:Config N):Op N:=current z (1,0)+current z (0,1)-current z (1,1)
lemma add_fields (z:Config N) (c:Color N):
    M z (1,1) c=M z (1,0) c+M z (0,1) c:=by
  apply LinearMap.ext;intro f
  simp [M,field,left_apply,Q,D_apply,K];ring
lemma cart_up (z:Config N) (c:Color N):br (cartan z) (left z (up c))=left z (up c):=by
  have h (a b d f:Op N):br (a+b-d) f=br a f+br b f-br d f:=by simp only [br_eq,add_mul,sub_mul,mul_add,mul_sub];abel
  rw [cartan,h];change br _ (M z (1,0) c)+br _ (M z (1,0) c)-br _ (M z (1,0) c)=M z (1,0) c
  rw [current_field,current_field,current_field,add_fields]
  have h₁:MesonPolarization.skew (1,0) (1,0)=0:=by norm_num [MesonPolarization.skew]
  have h₂:MesonPolarization.skew (0,1) (1,0)= -1:=by norm_num [MesonPolarization.skew]
  have h₃:MesonPolarization.skew (1,1) (1,0)= -1:=by norm_num [MesonPolarization.skew]
  rw [h₁,h₂,h₃,zero_smul,show ∀v:Op N,(-1:ℝ) • v= -v from (fun v=>neg_one_smul ℝ v),show ∀v:Op N,(-1:ℝ) • v= -v from (fun v=>neg_one_smul ℝ v)];abel
lemma highest_up (z:Config N) (c:Color N):br (current z (1,0)) (left z (up c))=0:=by
  rw [show left z (up c)=M z (1,0) c from rfl,current_field];simp [MesonPolarization.skew]
lemma words_grade (z:Config N) (w:List (Color N)):
    br (cartan z) (wop z (w.map up))=(w.length:ℝ) • wop z (w.map up) ∧
    br (current z (1,0)) (wop z (w.map up))=0:=by
  induction w with
  | nil=>simp [wop,br_eq]
  | cons c w ih=>
    simp only [List.map_cons,wop_cons,br_mul,cart_up,ih,highest_up,zero_mul,mul_zero,add_zero,List.length_cons,Nat.cast_add,Nat.cast_one,mul_smul_comm,add_smul,one_smul]
    constructor
    · abel
    · trivial
/-- Cartan is twice the physical spin. A non-null homogeneous cubic is the
highest weight three component (j=3/2), not a quadratic-sector descendant. -/
theorem cubic_highest (z:Config N):
    br (cartan z) (W z (primitive N))=(3:ℝ) • W z (primitive N) ∧
    br (current z (1,0)) (W z (primitive N))=0:=by
  unfold W;rw [map_sum,map_sum,Finset.smul_sum]
  constructor
  · apply sum_congr rfl;intro e he
    have deg:e.degree=3:=by by_contra h;exact mem_support_iff.mp he ((cubic_hom N).coeff_eq_zero h)
    rw [map_smul,(words_grade z (spine e)).1,spine_len,deg];exact smul_comm _ _ _
  · apply sum_eq_zero;intro e _;rw [map_smul,(words_grade z (spine e)).2,smul_zero]
def Wstar (z:Config N) (g:P N):Op N:=∑d∈g.support,g.coeff d • wop z ((spine d).map dn)
theorem operator_norm (z:Config N) (f g:P N):
    vacuum (W z f*Wstar z g)=ev z (pairedBC f g):=by
  unfold W Wstar pairedBC
  simp only [sum_mul,mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,←wop_append,vac_word,ev_word]
  rw [Finset.sum_comm];apply sum_congr rfl;intro e _;apply sum_congr rfl;intro d _;ring
theorem operator_nonzero (z:Config N) {f:P N} (hf:f≠0):W z f≠0:=by
  intro h;have hp:=fixed_positive z hf;rw [←operator_norm,h,zero_mul,map_zero] at hp;exact (lt_irrefl _ hp)
theorem physical_three (z:Config 3):W z (primitive 3)≠0 ∧
    br (cartan z) (W z (primitive 3))=(3:ℝ) • W z (primitive 3) ∧
    br (current z (1,0)) (W z (primitive 3))=0:=⟨operator_nonzero z (exists_from_three 0),cubic_highest z⟩
open scoped IsMulCommutative
def singleSite (z:Config N):Subalgebra ℝ (Op N):=Algebra.adjoin ℝ (Set.range (fun c:Color N=>left z (up c)))
local instance (z:Config N):IsMulCommutative (singleSite z):=by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ _
  apply sub_eq_zero.mp
  rw [elementary];simp [jump,up,field,MesonPolarization.skew]
def siteField (z:Config N) (c:Color N):singleSite z:=⟨left z (up c),Algebra.subset_adjoin (Set.mem_range_self _)⟩
def siteEval (z:Config N):P N→ₐ[ℝ](singleSite z):=aeval (siteField z)
def lift (z:Config N):P N→ₐ[ℝ]Op N:=(singleSite z).val.comp (siteEval z)
lemma lift_X (z:Config N) (c:Color N):lift z (X c)=left z (up c):=by simp [lift,siteEval,siteField]
lemma lift_word (z:Config N) (s:List (Color N)):lift z (word s)=wop z (s.map up):=by
  induction s with
  | nil=>simp [word,wop]
  | cons a s ih=>
    change lift z (X a*word s)=_;rw [map_mul,lift_X,ih];rfl
lemma lift_mono (z:Config N) (e:Index N) (a:ℝ):lift z (monomial e a)=
    a • wop z ((spine e).map up):=by
  have he:monomial e a=C a*word (spine e):=by rw [word_mono,ex_spine,C_mul_monomial,mul_one]
  rw [he,map_mul,lift_word,show C a=algebraMap ℝ (P N) a from rfl,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_one_mul]
theorem W_lift (z:Config N) (f:P N):W z f=lift z f:=by
  calc
    _=lift z (∑e∈f.support,monomial e (f.coeff e)):=by simp only [W,map_sum,lift_mono]
    _=lift z f:=congrArg _ f.as_sum.symm
def siteMatrix (z:Config N):Mat N (singleSite z):=fun i j=>siteField z (i,j)
/-- The word operator is literally the exact single-site trace of the cubed
traceless matrix, computed inside the commuting fixed-polarization slot algebra. -/
theorem literal_cubic (z:Config N):W z (primitive N)=
    ((trPower (siteMatrix z) 3:singleSite z):Op N):=by
  rw [W_lift];change ((siteEval z (trPower (generic N) 3):singleSite z):Op N)=_
  apply congrArg (fun v:singleSite z=>(v:Op N))
  have hh:(generic N).map (siteEval z)=(fun i j:Fin N=>siteField z (i,j)):=by
    apply Matrix.ext;intro i j;simp [generic,siteEval]
  exact (map_trPower (siteEval z) (generic N) 3).trans (congrArg (fun v:Mat N (singleSite z)=>trPower v 3) hh)
#print axioms fischer
#print axioms integrated_positive
#print axioms physical_three
#print axioms literal_cubic
#print axioms first_cubic
end
end AdS4CFT3.M2CubicPrimitive
