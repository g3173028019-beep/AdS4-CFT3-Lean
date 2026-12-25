import AdS4CFT3.M2Dunkl
/-! # Interacting finite-rank Ward identities in the k=1 mirror matrix sector
At fixed ordered eigenvalues the adjoint hypermultiplet has the MPW double-line
propagator. Its forward orientation matters. The Cartan-gap-dependent terms cancel
from adjacent commutators before any averaging or large-N limit. -/
namespace AdS4CFT3.M2MatrixWard
noncomputable section
open MvPolynomial GaussianWickQuadratic Finset
open MesonPolarization (Spinor skew)
open M2RankTwoMoments (H)
open scoped BigOperators
structure Field (N:ℕ) where
  i:Fin N
  j:Fin N
  p:Spinor
abbrev Slot (N:ℕ):=(Fin N×Fin N)×Fin 2
abbrev S (N:ℕ):=MvPolynomial (Slot N) ℝ
abbrev Op (N:ℕ):=Module.End ℝ (S N)
variable {N:ℕ}
def Q (f:Field N):S N:=C f.p.1*X ((f.i,f.j),0)+C f.p.2*X ((f.i,f.j),1)
def K (z:Fin N→ℝ) (f:Field N):ℝ:=1+H (z f.i-z f.j)
def edge (z:Fin N→ℝ) (f g:Field N):ℝ:=
  if (g.i,g.j)=(f.j,f.i) then K z f*skew f.p g.p else 0
def jump (f g:Field N):ℝ:=
  if (g.i,g.j)=(f.j,f.i) then 2*skew f.p g.p else 0
lemma H_swap (x y:ℝ):H (y-x)= -H (x-y):=by
  simp only [H,show Real.pi*(y-x)= -(Real.pi*(x-y)) by ring,Real.tanh_neg]
lemma gap_cancels (z:Fin N→ℝ) (f g:Field N):edge z f g-edge z g f=jump f g:=by
  by_cases h:(g.i,g.j)=(f.j,f.i)
  · have hi:=congrArg Prod.fst h;have hj:=congrArg Prod.snd h
    change g.i=f.j at hi;change g.j=f.i at hj
    simp only [edge,jump,if_pos h,hi,hj,if_pos rfl,K]
    simp only [if_true];rw [H_swap (z f.i) (z f.j)];unfold skew;ring
  · have hn:(f.i,f.j)≠(g.j,g.i):=fun h'=>h (Prod.ext (congrArg Prod.snd h').symm (congrArg Prod.fst h').symm)
    simp [edge,jump,h,hn]
def D (z:Fin N→ℝ) (f:Field N):Op N:=
  (K z f*f.p.1) • (pderiv ((f.j,f.i),(1:Fin 2))).toLinearMap-
    (K z f*f.p.2) • (pderiv ((f.j,f.i),(0:Fin 2))).toLinearMap
def left (z:Fin N→ℝ) (f:Field N):Op N:=LinearMap.mulLeft ℝ (Q f)+D z f
lemma D_apply (z:Fin N→ℝ) (f:Field N) (u:S N):D z f u=
    C (K z f*f.p.1)*pderiv ((f.j,f.i),1) u-C (K z f*f.p.2)*pderiv ((f.j,f.i),0) u:=by
  simp [D,Algebra.smul_def,algebraMap_eq,mul_assoc]
lemma left_apply (z:Fin N→ℝ) (f:Field N) (u:S N):left z f u=Q f*u+D z f u:=rfl
lemma leib (z:Fin N→ℝ) (f:Field N) (u v:S N):D z f (u*v)=D z f u*v+u*D z f v:=by
  simp only [D_apply,Derivation.leibniz,smul_eq_mul];ring
lemma linear_C (A:Op N) (r:ℝ) (u:S N):A (C r*u)=C r*A u:=by
  rw [show C r*u=r • u by simp [Algebra.smul_def,algebraMap_eq],map_smul,Algebra.smul_def,algebraMap_eq]
lemma partial_D (z:Fin N→ℝ) (f:Field N) (k:Slot N) (u:S N):pderiv k (D z f u)=D z f (pderiv k u):=by
  simp only [D_apply,map_sub,pderiv_C_mul]
  rw [pderiv_comm k ((f.j,f.i),1),pderiv_comm k ((f.j,f.i),0)]
lemma D_comm (z:Fin N→ℝ) (f g:Field N) (u:S N):D z f (D z g u)=D z g (D z f u):=by
  rw [D_apply z f,partial_D,partial_D,D_apply z f,map_sub,linear_C,linear_C]
lemma px (b a:Fin N×Fin N) (t r:Fin 2):
    pderiv (a,r) (X (b,t):S N)=if b=a ∧ t=r then 1 else 0:=by
  by_cases h:b=a ∧ t=r
  · obtain ⟨rfl,rfl⟩:=h;simp
  · rw [if_neg h,pderiv_X_of_ne];exact fun he=>h (Prod.mk.inj he)
lemma DQ (z:Fin N→ℝ) (f g:Field N):D z f (Q g)=C (edge z f g):=by
  simp only [D_apply,Q,map_add,pderiv_C_mul,px]
  by_cases h:(g.i,g.j)=(f.j,f.i) <;> simp [edge,h,skew] <;> ring
lemma D_left (z:Fin N→ℝ) (f g:Field N) (u:S N):
    D z f (left z g u)=C (edge z f g)*u+left z g (D z f u):=by
  rw [left_apply,map_add,leib,DQ,D_comm,left_apply];ring
theorem elementary (z:Fin N→ℝ) (f g:Field N):
    left z f*left z g-left z g*left z f=jump f g • (1:Op N):=by
  apply LinearMap.ext;intro u
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
    left_apply,map_add,leib,DQ]
  rw [D_comm z f g,←gap_cancels z,Algebra.smul_def,algebraMap_eq,map_sub];ring
def wop (z:Fin N→ℝ) (w:List (Field N)):Op N:=(w.map (left z)).prod
def vac (z:Fin N→ℝ) (w:List (Field N)):S N:=wop z w 1
lemma vac_nil (z:Fin N→ℝ):vac z []=1:=rfl
lemma vac_cons (z:Fin N→ℝ) (a:Field N) (w:List (Field N)):vac z (a::w)=left z a (vac z w):=by
  simp [vac,wop,Module.End.mul_apply]
lemma D_word (z:Fin N→ℝ) (f:Field N) (w:List (Field N)):
    D z f (vac z w)=((removeOne w).map (fun r=>C (edge z f r.1)*vac z r.2)).sum:=by
  induction w with
  | nil=>simp [removeOne,vac_nil,D_apply]
  | cons a l ih=>rw [vac_cons,D_left,ih,map_list_sum]
                 simp only [removeOne,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,linear_C,vac_cons]
def value (z:Fin N→ℝ) (w:List (Field N)):ℝ:=constantCoeff (vac z w)
lemma val_cons (z:Fin N→ℝ) (a:Field N) (w:List (Field N)):
    value z (a::w)=((removeOne w).map (fun r=>edge z a r.1*value z r.2)).sum:=by
  unfold value;rw [vac_cons,left_apply,D_word];simp [Q,map_list_sum,List.map_map,Function.comp_def]
def forward (z:Fin N→ℝ):Matrix (Field N) (Field N) ℝ:=edge z
def micro (z:Fin N→ℝ) (w:List (Field N)):ℝ:=
  if w.length%2=0 then labeledMoment (forward z) (w.length/2) w else 0
lemma mic_cons (z:Fin N→ℝ) (a:Field N) (w:List (Field N)):
    micro z (a::w)=((removeOne w).map (fun r=>edge z a r.1*micro z r.2)).sum:=by
  cases w with
  | nil=>simp [micro,removeOne]
  | cons b l=>
    have len (r:Field N×List (Field N)) (hr:r∈removeOne (b::l)):r.2.length=l.length:=by
      have hh:=M2CenterFactor.removeLen _ hr;simp only [List.length_cons] at hh;omega
    simp only [micro,List.length_cons]
    by_cases he:l.length%2=0
    · rw [if_pos (by omega),show (l.length+1+1)/2=l.length/2+1 by omega,labeledMoment]
      apply congrArg List.sum;apply List.map_congr_left;intro r hr;rw [len r hr,if_pos he];rfl
    · rw [if_neg (by omega)]
      have eq:((removeOne (b::l)).map (fun r=>edge z a r.1*(if r.2.length%2=0 then labeledMoment (forward z) (r.2.length/2) r.2 else 0))).sum=
          ((removeOne (b::l)).map (fun _=> (0:ℝ))).sum:=by
        apply congrArg List.sum;apply List.map_congr_left;intro r hr;simp [len r hr,he]
      rw [eq];simp
theorem microscopic_wick (z:Fin N→ℝ) (w:List (Field N)):micro z w=value z w:=by
  generalize hn:w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih=>
    cases w with
    | nil=>simp [micro,value,vac_nil,labeledMoment]
    | cons a w=>
      rw [mic_cons,val_cons];apply congrArg List.sum;apply List.map_congr_left;intro r hr
      have len:=M2CenterFactor.removeLen _ hr
      rw [ih r.2.length (by simp only [List.length_cons] at hn;omega) r.2 rfl]
def atOne:Op N→ₗ[ℝ]S N where
  toFun A:=A 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def vacuum:Op N→ₗ[ℝ]ℝ:=(MvPolynomial.aeval (fun _:Slot N=>(0:ℝ))).toLinearMap.comp atOne
lemma vac_word (z:Fin N→ℝ) (w:List (Field N)):vacuum (wop z w)=micro z w:=by
  rw [microscopic_wick];simp [vacuum,atOne,value,vac]
def tested (z:Fin N→ℝ) (pre post:List (Field N)):Op N→ₗ[ℝ]ℝ:=
  vacuum.comp ((LinearMap.mulRight ℝ (wop z post)).comp (LinearMap.mulLeft ℝ (wop z pre)))
lemma tested_word (z:Fin N→ℝ) (l w r:List (Field N)):tested z l r (wop z w)=micro z (l++w++r):=by
  rw [←vac_word];change vacuum ((wop z l*wop z w)*wop z r)=vacuum _
  congr 1;simp [wop,mul_assoc]
abbrev Color (N:ℕ):=Fin N×Fin N
def field (p:Spinor) (c:Color N):Field N:=⟨c.1,c.2,p⟩
def M (z:Fin N→ℝ) (p:Spinor) (c:Color N):Op N:=left z (field p c)
def br (a:Op N):Op N→ₗ[ℝ]Op N:=LinearMap.mulLeft ℝ a-LinearMap.mulRight ℝ a
lemma br_eq (a b:Op N):br a b=a*b-b*a:=rfl
lemma br_mul (a b c:Op N):br a (b*c)=br a b*c+b*br a c:=by simp only [br_eq,mul_sub,sub_mul,mul_assoc];abel
lemma br_mul_left (a b c:Op N):br (a*b) c=a*br b c+br a c*b:=by simp only [br_eq,mul_sub,sub_mul,mul_assoc];abel
lemma br_sum_left {I:Type*} (s:Finset I) (f:I→Op N) (u:Op N):br (∑i∈s,f i) u=∑i∈s,br (f i) u:=by
  simp only [br_eq,sum_mul,mul_sum,Finset.sum_sub_distrib]
lemma br_smul_left (r:ℝ) (u v:Op N):br (r • u) v=r • br u v:=by
  rw [br_eq,br_eq,smul_mul_assoc,mul_smul_comm,smul_sub]
lemma field_br (z:Fin N→ℝ) (p q:Spinor) (c d:Color N):
    br (M z p c) (M z q d)=if d=c.swap then (2*skew p q) • (1:Op N) else 0:=by
  rw [br_eq,M,M,elementary];change (if d=c.swap then 2*skew p q else 0) • (1:Op N)=_
  split_ifs <;> simp
def current (z:Fin N→ℝ) (p:Spinor):Op N:=(1/4:ℝ) • ∑c:Color N,M z p c*M z p c.swap
theorem current_field (z:Fin N→ℝ) (p q:Spinor) (d:Color N):
    br (current z p) (M z q d)=skew p q • M z p d:=by
  rw [current,br_smul_left,br_sum_left]
  have key (c:Color N):br (M z p c*M z p c.swap) (M z q d)=
      (if c=d then (2*skew p q) • M z p c else 0)+
      (if c=d.swap then (2*skew p q) • M z p c.swap else 0):=by
    rw [br_mul_left,field_br,field_br,Prod.swap_swap]
    have he:d=c.swap ↔ c=d.swap:=⟨fun h=>by rw [h,Prod.swap_swap],fun h=>by rw [h,Prod.swap_swap]⟩
    by_cases ha:c=d <;> by_cases hb:c=d.swap <;>
      simp [ha,hb,he,eq_comm,mul_smul_one,smul_one_mul] <;> grind 
  simp_rw [key]
  rw [sum_add_distrib];simp only [sum_ite_eq',mem_univ,if_true,Prod.swap_swap]
  rw [←add_smul,smul_smul];congr 1;ring
def rotate (p:Spinor):List (Field N)→List (ℝ×List (Field N))
  | []=>[]
  | a::w=>(skew p a.p,{a with p:=p}::w)::((rotate p w).map (fun r=>(r.1,a::r.2)))
lemma current_one (z:Fin N→ℝ) (p:Spinor) (a:Field N):
    br (current z p) (left z a)=skew p a.p • left z {a with p:=p}:=by
  cases a with | mk i j q=>exact current_field z p q (i,j)
lemma wop_cons (z:Fin N→ℝ) (a:Field N) (w:List (Field N)):wop z (a::w)=left z a*wop z w:=rfl
theorem word_ward (z:Fin N→ℝ) (p:Spinor) (w:List (Field N)):
    br (current z p) (wop z w)=((rotate p w).map (fun r=>r.1 • wop z r.2)).sum:=by
  induction w with
  | nil=>simp [wop,rotate,br_eq]
  | cons a w ih=>
    rw [wop_cons,br_mul,current_one,ih]
    let t:=LinearMap.mulLeft ℝ (left z a)
    change _+t ((List.map _ _).sum)=_
    rw [map_list_sum,List.map_map]
    simp only [rotate,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,wop_cons,
      map_smul,smul_mul_assoc];rfl
def two (p:Spinor) (c:Color N):List (Field N):=[field p c,field p c.swap]
lemma wop_two (z:Fin N→ℝ) (p:Spinor) (c:Color N):wop z (two p c)=M z p c*M z p c.swap:=by
  simp [two,wop,M]
lemma wop_append (z:Fin N→ℝ) (a b:List (Field N)):wop z (a++b)=wop z a*wop z b:=by simp [wop]
/-- The adjacent insertions of the original quadratic trace on the two sides
of a word, with arbitrary external fields. Both sides are the actual labeled
mirror Wick sums, not formal commutator definitions. -/
theorem fixed_ward (z:Fin N→ℝ) (p:Spinor) (pre w post:List (Field N)):
    (1/4:ℝ)*(∑c:Color N,(micro z ((pre++(two p c++w))++post)-
      micro z ((pre++(w++two p c))++post)))=
      ((rotate p w).map (fun r=>r.1*micro z ((pre++r.2)++post))).sum:=by
  let T:=tested z pre post
  have h:=congrArg T (word_ward z p w)
  rw [current,br_smul_left,br_sum_left,map_smul,map_sum,map_list_sum,List.map_map] at h
  have pair (c:Color N):T (br (M z p c*M z p c.swap) (wop z w))=
      micro z ((pre++(two p c++w))++post)-micro z ((pre++(w++two p c))++post):=by
    rw [br_eq,←wop_two,←wop_append,←wop_append,map_sub]
    exact congrArg₂ (·-·) (tested_word z pre _ post) (tested_word z pre _ post)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,pair,T,tested_word] using h
open MeasureTheory
open scoped BoundedContinuousFunction
abbrev Config (N:ℕ):=Fin N→ℝ
abbrev BC (N:ℕ):=BoundedContinuousFunction (Config N) ℝ
def gapBC (f:Field N):BC N:=BoundedContinuousFunction.ofNormedAddCommGroup
  (fun z=>H (z f.i-z f.j)) (M2RankTwoMoments.H_cont.comp ((continuous_apply _).sub (continuous_apply _))) 1
    (fun _=>M2RankTwoMoments.H_bound _)
def edgeBC (f g:Field N):BC N:=
  if (g.i,g.j)=(f.j,f.i) then (1+gapBC f)*BoundedContinuousFunction.const _ (skew f.p g.p) else 0
abbrev ev (z:Config N):BC N→ₗ[ℝ]ℝ:=(BoundedContinuousFunction.evalCLM ℝ z).toLinearMap
lemma ev_edge (z:Config N) (f g:Field N):ev z (edgeBC f g)=edge z f g:=by
  unfold edgeBC edge;split_ifs <;> rfl
def momentsBC : ℕ→List (Field N)→BC N
  | 0,[]=>1 | 0,_::_=>0 | _+1,[]=>0
  | k+1,a::l=>((removeOne l).map (fun r=>edgeBC a r.1*momentsBC k r.2)).sum
lemma ev_moments (z:Config N) (k:ℕ) (w:List (Field N)):ev z (momentsBC k w)=labeledMoment (forward z) k w:=by
  induction k generalizing w with
  | zero=>cases w <;> rfl
  | succ k ih=>
    cases w with
    | nil=>rfl
    | cons a w=>
      rw [momentsBC,map_list_sum,labeledMoment,List.map_map]
      apply congrArg List.sum;apply List.map_congr_left;intro r _
      change ev z (edgeBC a r.1)*ev z (momentsBC k r.2)=_
      rw [ev_edge,ih];rfl
def wordBC (w:List (Field N)):BC N:=if w.length%2=0 then momentsBC (w.length/2) w else 0
lemma ev_word (z:Config N) (w:List (Field N)):ev z (wordBC w)=micro z w:=by
  unfold wordBC micro;split_ifs;exact ev_moments _ _ _;rfl
/-- x are the previously integrated Fermi-gas eigenvalues; σ=x/(2π) are the
MPW mirror coordinates in which the fixed-gapped propagator above is written. -/
def coord (x:Config N):Config N:=fun i=>x i/(2*Real.pi)
lemma cont_coord:Continuous (coord (N:=N)):=by unfold coord;fun_prop
def den (N:ℕ):ℝ:=∫x:Config N,QuantumGas.minor 1 x
lemma den_pos (N:ℕ):0<den N:=by
  have h:=QuantumGas.fredholm_pos (k:=1) (by decide) N
  exact (div_pos_iff_of_pos_right (by positivity:(0:ℝ)<(N.factorial:ℝ))).mp h
lemma gap_integrable (f:BC N):Integrable (fun x:Config N=>QuantumGas.minor 1 x*f (coord x)):=by
  have hh:Integrable (fun x:Config N=>QuantumGas.minor 1 x*‖f‖):=(QuantumGas.minor_integrable (k:=1) (by decide)).mul_const _
  apply hh.mono' (((QuantumGas.continuous_minor (k:=1) (by decide)).mul (f.continuous.comp cont_coord)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall;intro x
  change ‖QuantumGas.minor 1 x*f (coord x)‖≤QuantumGas.minor 1 x*‖f‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (QuantumGas.minor_bounds (k:=1) (by decide) x).1]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (QuantumGas.minor_bounds (k:=1) (by decide) x).1
def avg:BC N→ₗ[ℝ]ℝ where
  toFun f:=(∫x:Config N,QuantumGas.minor 1 x*f (coord x))/den N
  map_add' f g:=by
    simp only [BoundedContinuousFunction.add_apply,mul_add,integral_add (gap_integrable f) (gap_integrable g),add_div]
  map_smul' r f:=by
    simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀x:Config N,QuantumGas.minor 1 x*(r*f (coord x))=r*(QuantumGas.minor 1 x*f (coord x)) by intro;ring]
    rw [integral_const_mul];ring
def observed (w:List (Field N)):ℝ:=avg (wordBC w)
lemma bc_ext {u v:BC N} (h:∀z:Config N,ev z u=ev z v):u=v:=DFunLike.ext _ _ h
theorem integrated_ward (p:Spinor) (pre w post:List (Field N)):
    (1/4:ℝ)*(∑c:Color N,(observed ((pre++(two p c++w))++post)-
      observed ((pre++(w++two p c))++post)))=
      ((rotate p w).map (fun r=>r.1*observed ((pre++r.2)++post))).sum:=by
  have h:(1/4:ℝ) • (∑c:Color N,(wordBC ((pre++(two p c++w))++post)-
      wordBC ((pre++(w++two p c))++post)))=
      ((rotate p w).map (fun r=>r.1 •wordBC ((pre++r.2)++post))).sum:=by
    apply bc_ext;intro z
    simp only [map_smul,map_sum,map_sub,map_list_sum,List.map_map,Function.comp_def,ev_word,smul_eq_mul]
    exact fixed_ward z p pre w post
  have hh:=congrArg avg h
  simpa only [map_smul,map_sum,map_sub,map_list_sum,List.map_map,Function.comp_def,observed,smul_eq_mul] using hh
theorem observed_integral (w:List (Field N)):
    observed w=(∫x:Config N,QuantumGas.minor 1 x*micro (coord x) w)/den N:=by
  change (∫x:Config N,QuantumGas.minor 1 x*ev (coord x) (wordBC w))/_=_
  simp_rw [ev_word]
theorem true_density (x:Config N):QuantumGas.minor 1 x=
    (∏i,QuantumGas.weight 1 (x i))*
      QuantumGas.pairProd (fun i j=>H (coord x j-coord x i))^2:=by
  rw [QuantumGas.minor_eq_reduced (by decide : 0<1)]
  unfold QuantumGas.reducedIntegrand
  have h:(fun i j=>Real.tanh ((x j-x i)/(2*(1:ℝ))))=
      (fun i j=>H (coord x j-coord x i)):=by
    funext i j;unfold H coord;apply congrArg Real.tanh;field_simp [Real.pi_ne_zero] <;> ring
  simp only [Nat.cast_one];rw [h]
abbrev Mat (N:ℕ):=Matrix (Fin N) (Fin N) (Op N)
def mat (z:Config N) (p:Spinor):Mat N:=fun i j=>M z p (i,j)
def bmat (u:Op N) (A:Mat N):Mat N:=fun i j=>br u (A i j)
lemma bmat_one (u:Op N):bmat u 1=0:=by
  apply Matrix.ext;intro i j;by_cases h:i=j <;> simp [bmat,Matrix.one_apply,h,br_eq]
lemma bmat_mul (u:Op N) (A B:Mat N):bmat u (A*B)=bmat u A*B+A*bmat u B:=by
  apply Matrix.ext;intro i j
  simp only [bmat,Matrix.mul_apply,Matrix.add_apply,map_sum,br_mul,sum_add_distrib]
lemma bmat_field (z:Config N) (p q:Spinor):bmat (current z p) (mat z q)=skew p q • mat z p:=by
  apply Matrix.ext;intro i j;exact current_field z p q (i,j)
def spWords (p:Spinor):List Spinor→List (ℝ×List Spinor)
  | []=>[]
  | a::w=>(skew p a,p::w)::((spWords p w).map (fun r=>(r.1,a::r.2)))
def matWord (z:Config N) (w:List Spinor):Mat N:=(w.map (mat z)).prod
def trWord (z:Config N) (w:List Spinor):Op N:=(matWord z w).trace
lemma bm_word (z:Config N) (p:Spinor) (w:List Spinor):bmat (current z p) (matWord z w)=
    ((spWords p w).map (fun r=>r.1 • matWord z r.2)).sum:=by
  induction w with
  | nil=>simp [bmat_one,matWord,spWords]
  | cons q w ih=>
    change bmat (current z p) (mat z q*matWord z w)=_
    rw [bmat_mul,bmat_field,ih]
    let f:=LinearMap.mulLeft ℝ (mat z q)
    change _+f ((List.map _ _).sum)=_
    rw [map_list_sum,List.map_map]
    simp only [spWords,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,map_smul,smul_mul_assoc];rfl
def trL:Mat N→ₗ[ℝ]Op N where
  toFun:=Matrix.trace
  map_add':=Matrix.trace_add
  map_smul':=by intro r m;exact Matrix.trace_smul r m
/-- The full noncommutative color traces, not only the individual field slots,
transform as the sum of their independent spinor rotations at every finite N. -/
theorem trace_ward (z:Config N) (p:Spinor) (w:List Spinor):br (current z p) (trWord z w)=
    ((spWords p w).map (fun r=>r.1 • trWord z r.2)).sum:=by
  have ht:br (current z p) (trWord z w)=trL (bmat (current z p) (matWord z w)):=by
    simp [trWord,trL,Matrix.trace,Matrix.diag,bmat,map_sum]
  rw [ht,bm_word,map_list_sum,List.map_map];simp only [Function.comp_def,map_smul];rfl
#print axioms elementary
#print axioms integrated_ward
#print axioms trace_ward
end
end AdS4CFT3.M2MatrixWard
