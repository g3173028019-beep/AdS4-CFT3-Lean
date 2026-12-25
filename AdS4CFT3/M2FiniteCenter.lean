import AdS4CFT3.M2TraceExclusion
import AdS4CFT3.M2CenterWeyl
/-! # Finite-rank protected center of mass
Literal trace/traceless separation, before and after the normalized gap average.
No claim is made that the full higher-rank protected algebra is a Dunkl algebra. -/
namespace AdS4CFT3.M2FiniteCenter
noncomputable section
open M2MatrixWard M2CubicPrimitive M2TraceExclusion MvPolynomial Finset
open MesonPolarization (Spinor skew)
open scoped BigOperators
variable {N:ℕ}
section Shift
variable {R:Type*} [CommRing R]
lemma shift_trace (A:Mat N R) (s:R) (k:ℕ):((A+s • 1)^k).trace=
    ∑i∈range (k+1),(k.choose i:R)*s^(k-i)*(A^i).trace:=by
  have h:Commute A (s • 1):=by change A*(s•1)=(s•1)*A;rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  rw [h.add_pow,Matrix.trace_sum];apply sum_congr rfl;intro i _
  rw [smul_pow,one_pow,Matrix.mul_smul,Matrix.mul_one,
    show (↑(k.choose i):Mat N R)=(k.choose i:R) • (1:Mat N R) by
      ext a b;by_cases ha:a=b <;> simp [Matrix.one_apply,Matrix.smul_apply,ha,Matrix.natCast_apply],
    Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring
end Shift
def scalar (n:ℕ):P n:=C ((n:ℝ)⁻¹)*(generic n).trace
def rel (n k:ℕ):P n:=trPower (generic n) k
def centerMap (n:ℕ):P n→ₐ[ℝ]P n:=atMat (strip (generic n))
lemma centerMap_p (n k:ℕ):centerMap n (p n k)=rel n k:=at_p _ _
lemma rel_zero (n:ℕ):rel n 0=n:=by simp [rel,trPower]
lemma rel_one (n:ℕ):rel (n+1) 1=0:=by simpa [rel,trPower] using strip_tr (generic (n+1)) (by omega)
def g (n:ℕ):Fin (n+1)→P (n+1):=Fin.cases (p (n+1) 1) (fun i=>rel (n+1) (i.val+2))
def split (n:ℕ):T (n+1)→ₐ[ℝ]P (n+1):=aeval (g n)
def relative (n:ℕ):T n→ₐ[ℝ]P (n+1):=aeval fun i:Fin n=>rel (n+1) (i.val+2)
lemma p_one (n:ℕ):p (n+1) 1∈(split n).range:=⟨X 0,by simp [split,g]⟩
lemma rel_low {n k:ℕ} (hk:k≤n+1):rel (n+1) k∈(split n).range:=by
  cases k with
  | zero=>rw [rel_zero];exact Subalgebra.natCast_mem _ _
  | succ k=>cases k with
    | zero=>rw [rel_one];exact Subalgebra.zero_mem _
    | succ k=>exact ⟨X ((⟨k,by omega⟩:Fin n).succ),by simp [split,g]⟩
lemma scalar_mem {n:ℕ} (K:Subalgebra ℝ (P n)) (h:p n 1∈K):scalar n∈K:=by
  change C _*(generic n).trace∈K;apply K.mul_mem (K.algebraMap_mem _);simpa [p] using h
lemma rel_raw (n k:ℕ):rel n k=
    ∑i∈range (k+1),(k.choose i:P n)*(-scalar n)^(k-i)*p n i:=by
  unfold rel trPower strip;rw [sub_eq_add_neg,←neg_smul];exact shift_trace _ _ _
lemma raw_rel (n k:ℕ):p n k=
    ∑i∈range (k+1),(k.choose i:P n)*(scalar n)^(k-i)*rel n i:=by
  have h:strip (generic n)+scalar n • 1=generic n:=by change generic n-scalar n • 1+scalar n • 1=generic n;exact sub_add_cancel _ _
  change ((generic n)^k).trace=_;rw [←h] <;> first | exact shift_trace _ _ _ | rfl
lemma p_mem_trace (n k:ℕ):p n k∈(trAlg n).range:=by
  cases k with
  | zero=>simpa [p] using (trAlg n).range.natCast_mem n
  | succ k=>exact trace_cutoff _ _
lemma rel_mem_trace (n k:ℕ):rel n k∈(trAlg n).range:=by
  rw [rel_raw];apply Subalgebra.sum_mem _;intro i _
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _)
    (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (scalar_mem _ (p_mem_trace _ _))) _)) (p_mem_trace ..)
lemma split_eq (n:ℕ):(split n).range=(trAlg (n+1)).range:=by
  apply le_antisymm
  · apply generated;intro i;rw [split,aeval_X];refine Fin.cases (p_mem_trace ..) (fun j=>rel_mem_trace ..) i
  · apply generated;intro i;rw [trAlg,aeval_X,raw_rel];apply Subalgebra.sum_mem _;intro j hj
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _)
      (Subalgebra.pow_mem _ (scalar_mem _ (p_one n)) _)) (rel_low (by have :=mem_range.mp hj;omega))
lemma same_free {n:ℕ} {R:Type*} [CommRing R] [Algebra ℝ R] (f g:T n→ₐ[ℝ]R)
    (hf:Function.Injective f) (h:g.range=f.range):Function.Injective g:=by
  let e:=AlgEquiv.ofInjective f hf
  let H:=g.codRestrict f.range (fun a=>h ▸ (show g a∈g.range from ⟨a,rfl⟩))
  let J:=e.symm.toAlgHom.comp H
  have hs:Function.Surjective J:=by
    intro x;have hx:f x∈g.range:=h.symm ▸ (show f x∈f.range from ⟨x,rfl⟩)
    obtain ⟨y,hy⟩:=hx;refine ⟨y,?_⟩
    apply e.injective;change e (e.symm (H y))=e x;rw [e.apply_symm_apply]
    exact Subtype.ext hy
  have hi:=hopf J.toRingHom hs
  intro x y hxy;apply hi
  exact congrArg e.symm (show H x=H y from Subtype.ext hxy)
theorem split_free (n:ℕ):Function.Injective (split n):=
  same_free _ _ (trace_independent (n+1)) (split_eq n)
lemma rel_split (n:ℕ):(split n).comp (rename Fin.succ)=relative n:=by
  apply MvPolynomial.algHom_ext;intro i;simp [split,g,relative]
theorem relative_free (n:ℕ):Function.Injective (relative n):=by
  rw [←rel_split]
  exact (split_free n).comp (rename_injective _ (Fin.succ_injective n))
lemma rel_mem (n k:ℕ):rel (n+1) k∈(relative n).range:=by
  have h:(centerMap (n+1)).comp (trAlg (n+1))=
      (relative n).comp (aeval (Fin.cases 0 (fun i:Fin n=>X i))):=by
    apply MvPolynomial.algHom_ext;intro i;refine Fin.cases ?_ (fun j=>?_) i
    · simp [trAlg,centerMap_p,rel_one]
    · simp [trAlg,centerMap_p,relative]
  obtain ⟨f,hf⟩:=p_mem_trace (n+1) k
  refine ⟨aeval (Fin.cases 0 (fun i:Fin n=>X i)) f,?_⟩
  exact (DFunLike.congr_fun h f).symm.trans ((congrArg (centerMap (n+1)) hf).trans (centerMap_p _ _))
theorem all_relative (n:ℕ):Algebra.adjoin ℝ (Set.range (rel (n+1)))=(relative n).range:=by
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨k,rfl⟩;exact rel_mem .. 
  · apply generated;intro i;simp only [relative,aeval_X];exact Algebra.subset_adjoin (Set.mem_range_self _)
theorem relative_gram (n:ℕ) {f:T n} (h:f≠0):0<paired (relative n f) (relative n f):=
  integrated_positive (fun he=>h (relative_free n (he.trans (map_zero _).symm)))
def scale (N:ℕ):ℝ:=(Real.sqrt (N:ℝ))⁻¹
lemma scale_norm [NeZero N]:scale N*((N:ℝ)*scale N)=1:=by
  have hp:(0:ℝ)<N:=by exact_mod_cast (NeZero.pos N)
  have h:=Real.sq_sqrt hp.le
  have hs:=Real.sqrt_pos.mpr hp
  unfold scale;field_simp;linarith
def diagF (p:Spinor) (i:Fin N):Field N:=field p (i,i)
def factor (f:Field N):ℝ:=if f.i=f.j then scale N else 0
def cm {E:Type*} [AddCommMonoid E] [Module ℝ E] (a:Field N→E) (p:Spinor):E:=
  scale N • ∑i,a (diagF p i)
def remF {E:Type*} [AddCommGroup E] [Module ℝ E] (a:Field N→E) (f:Field N):E:=
  a f - factor f • cm a f.p
lemma cm_map {E F:Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (f:E→ₗ[ℝ]F) (a:Field N→E) (p:Spinor):f (cm a p)=cm (fun u=>f (a u)) p:=by simp [cm]
lemma rem_map {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f:E→ₗ[ℝ]F) (a:Field N→E) (u:Field N):f (remF a u)=remF (fun b=>f (a b)) u:=by
  simp [remF,cm_map]
def opCom (B:Op N):Op N→ₗ[ℝ]Op N:=LinearMap.mulRight ℝ B-LinearMap.mulLeft ℝ B
lemma opCom_apply (A B:Op N):opCom B A=br A B:=rfl
lemma diag_sum (f:Field N) (a:ℝ):
    (∑i:Fin N, if f.i=i ∧ f.j=i then a else 0)=(if f.i=f.j then a else 0):=by
  by_cases h:f.i=f.j
  · simp [h]
  · have hn (i:Fin N):¬(f.i=i ∧ f.j=i):=fun e=>h (e.1.trans e.2.symm)
    simp [hn,h]
lemma sum_comm_field (A B:Field N→Op N) (m:ℝ)
    (h:∀p i f,br (A (diagF p i)) (B f)=
      (if f.i=i ∧ f.j=i then m*skew p f.p else 0) • (1:Op N))
    (p:Spinor) (f:Field N):
    br (cm A p) (B f)=(factor f*(m*skew p f.p)) • (1:Op N):=by
  rw [←opCom_apply,cm_map,cm];simp_rw [opCom_apply,h]
  rw [←Finset.sum_smul,diag_sum,smul_smul]
  by_cases hf:f.i=f.j <;> simp [factor,hf]
lemma sum_comm_sum [NeZero N] (A B:Field N→Op N) (m:ℝ)
    (h:∀p i f,br (A (diagF p i)) (B f)=
      (if f.i=i ∧ f.j=i then m*skew p f.p else 0) • (1:Op N))
    (p q:Spinor):br (cm A p) (cm B q)=(m*skew p q) • (1:Op N):=by
  rw [cm_map,cm];simp_rw [sum_comm_field A B m h]
  simp only [factor,diagF,field,if_true,Finset.sum_const,card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_eq_mul]
  rw [show scale N*((N:ℝ)*(scale N*(m*skew p q)))=m*skew p q by
    rw [←mul_assoc,←mul_assoc,show scale N*↑N*scale N=1 by rw [mul_assoc,scale_norm],one_mul]]
lemma sum_comm_rem [NeZero N] (A B:Field N→Op N) (m:ℝ)
    (h:∀p i f,br (A (diagF p i)) (B f)=
      (if f.i=i ∧ f.j=i then m*skew p f.p else 0) • (1:Op N))
    (p:Spinor) (f:Field N):br (cm A p) (remF B f)=0:=by
  rw [remF,map_sub,map_smul,sum_comm_field A B m h,sum_comm_sum A B m h,smul_smul,sub_self]
lemma D_comm_diag (z:Config N) (p:Spinor) (i:Fin N) (f:Field N):
    br (D z (diagF p i)) (left z f)=
      (if f.i=i ∧ f.j=i then 1*skew p f.p else 0) • (1:Op N):=by
  apply LinearMap.ext;intro u
  simp only [br_eq,LinearMap.sub_apply,Module.End.mul_apply,D_left,
    LinearMap.smul_apply,Module.End.one_apply,add_sub_cancel_right]
  rw [Algebra.smul_def];simp [edge,diagF,field,K,M2RankTwoMoments.H,Prod.ext_iff,algebraMap_eq]
lemma L_comm_diag (z:Config N) (p:Spinor) (i:Fin N) (f:Field N):
    br (left z (diagF p i)) (left z f)=
      (if f.i=i ∧ f.j=i then 2*skew p f.p else 0) • (1:Op N):=by
  rw [br_eq,elementary];simp [jump,diagF,field,Prod.ext_iff]
theorem center_weyl [NeZero N] (z:Config N) (p q:Spinor):
    br (cm (left z) p) (cm (left z) q)=(2*skew p q) • (1:Op N):=
  sum_comm_sum _ _ _ (L_comm_diag z) _ _
theorem center_relative_commute [NeZero N] (z:Config N) (p:Spinor) (f:Field N):
    Commute (cm (left z) p) (remF (left z) f):=
  sub_eq_zero.mp (sum_comm_rem _ _ _ (L_comm_diag z) p f)
lemma deriv_relative_commute [NeZero N] (z:Config N) (p:Spinor) (f:Field N):
    Commute (cm (D z) p) (remF (left z) f):=
  sub_eq_zero.mp (sum_comm_rem _ _ _ (D_comm_diag z) p f)
abbrev Letter (n:ℕ):=Spinor⊕Field n
def op (z:Config N):Letter N→Op N:=Sum.elim (cm (left z)) (remF (left z))
def centers (w:List (Letter N)):List Spinor:=w.filterMap (fun t=>Sum.elim some (fun _=>none) t)
def relatives (w:List (Letter N)):List (Field N):=w.filterMap (fun t=>Sum.elim (fun _=>none) some t)
def cop (z:Config N) (w:List Spinor):Op N:=(w.map (cm (left z))).prod
def rop (z:Config N) (w:List (Field N)):Op N:=(w.map (remF (left z))).prod
lemma sort_word [NeZero N] (z:Config N) (w:List (Letter N)):
    (w.map (op z)).prod=cop z (centers w)*rop z (relatives w):=by
  induction w with
  | nil=>simp [cop,rop,centers,relatives]
  | cons a w ih=>cases a with
    | inl p=>simpa [op,centers,relatives,cop,rop,List.filterMap_cons,mul_assoc] using
        congrArg (fun X:Op N=>cm (left z) p*X) ih
    | inr f=>
      have hc:Commute (remF (left z) f) (cop z (centers w)):=by
        apply Commute.list_prod_right;intro b hb
        obtain ⟨p,_,rfl⟩:=List.mem_map.mp hb;exact (center_relative_commute z p f).symm
      change remF (left z) f*(w.map (op z)).prod=cop z (centers w)*(remF (left z) f*rop z (relatives w))
      rw [ih,←mul_assoc,hc.eq,mul_assoc]
lemma cm_app (a:Field N→Op N) (p:Spinor) (u:S N):(cm a p) u=cm (fun f=>a f u) p:=by
  simp [cm,LinearMap.sum_apply,LinearMap.smul_apply]
lemma deriv_one (z:Config N) (p:Spinor):cm (D z) p (1:S N)=0:=by simp [cm_app,cm,D_apply]
lemma rel_ker [NeZero N] (z:Config N) (p:Spinor) (w:List (Field N)):
    cm (D z) p (rop z w 1)=0:=by
  have h:Commute (cm (D z) p) (rop z w):=by
    apply Commute.list_prod_right;intro b hb
    obtain ⟨f,_,rfl⟩:=List.mem_map.mp hb;exact deriv_relative_commute z p f
  have he:=congrArg (fun B:Op N=>B 1) h.eq
  change cm (D z) p (rop z w 1)=rop z w (cm (D z) p 1) at he
  rw [he,deriv_one,map_zero]
lemma center_leib (z:Config N) (p:Spinor) (u v:S N):
    cm (left z) p (u*v)=cm (left z) p u*v+u*cm (D z) p v:=by
  rw [cm_app,cm_app,cm_app]
  simp only [cm,left_apply,leib,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,smul_add,smul_mul_assoc,mul_smul_comm,mul_assoc];abel
lemma vac_product [NeZero N] (z:Config N) (c:List Spinor) (r:List (Field N)):
    (cop z c) (rop z r 1)=cop z c 1*rop z r 1:=by
  induction c with
  | nil=>simp [cop]
  | cons p c ih=>
    change cm (left z) p (cop z c (rop z r 1))=cm (left z) p (cop z c 1)*_
    rw [ih,center_leib,rel_ker,mul_zero,add_zero]
theorem fixed_factor [NeZero N] (z:Config N) (w:List (Letter N)):
    vacuum ((w.map (op z)).prod)=vacuum (cop z (centers w))*vacuum (rop z (relatives w)):=by
  rw [sort_word]
  change aeval (fun _:Slot N=> (0:ℝ)) (cop z (centers w) (rop z (relatives w) 1))=_
  rw [vac_product,map_mul];rfl
def expand {E:Type*} [AddCommGroup E] [Module ℝ E]:
  List (Letter N)→(List (Field N)→E)→E
  | [],a=>a []
  | (.inl p)::w,a=>cm (fun f=>expand w (fun t=>a (f::t))) p
  | (.inr f)::w,a=>remF (fun b=>expand w (fun t=>a (b::t))) f
lemma expand_map {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L:E→ₗ[ℝ]F) (w:List (Letter N)) (a:List (Field N)→E):
    L (expand w a)=expand w (fun s=>L (a s)):=by
  induction w generalizing a with
  | nil=>rfl
  | cons t w ih=>cases t with
    | inl p=>simp only [expand,cm_map,ih]
    | inr f=>simp only [expand,rem_map,ih]
lemma expand_op (z:Config N) (w:List (Letter N)):(w.map (op z)).prod=expand w (wop z):=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    have h (f:Field N):left z f*(w.map (op z)).prod=expand w (fun t=>wop z (f::t)):=by
      rw [ih];exact expand_map (LinearMap.mulLeft ℝ (left z f)) w (wop z)
    cases a with
    | inl p=>change cm (left z) p*(w.map _).prod=cm _ p
             exact (cm_map (LinearMap.mulRight ℝ (w.map (op z)).prod) (left z) p).trans
               (congrArg (fun b:Field N→Op N=>cm b p) (funext h))
    | inr f=>change remF (left z) f*(w.map _).prod=remF _ f
             exact (rem_map (LinearMap.mulRight ℝ (w.map (op z)).prod) (left z) f).trans
               (congrArg (fun b:Field N→Op N=>remF b f) (funext h))
def mixedBC (w:List (Letter N)):BC N:=expand w wordBC
def mixed (w:List (Letter N)):ℝ:=avg (mixedBC w)
lemma literal_average (w:List (Letter N)):mixed w=expand w observed:=expand_map avg _ _
lemma ev_mixed (z:Config N) (w:List (Letter N)):ev z (mixedBC w)=vacuum ((w.map (op z)).prod):=by
  rw [mixedBC,expand_map,expand_op,expand_map]
  simp only [ev_word,vac_word]
lemma cm_gap (z:Config N) (p:Spinor):cm (left z) p=cm (left (0:Config N)) p:=by
  unfold cm;apply congrArg (fun A:Op N=>scale N • A);apply sum_congr rfl;intro i _
  apply LinearMap.ext;intro u;simp [left_apply,D_apply,K,diagF,field]
lemma free_gap (z:Config N) (c:List Spinor):cop z c=cop (0:Config N) c:=by
  unfold cop;rw [show cm (left z)=cm (left (0:Config N)) from funext (cm_gap z)]
theorem integrated_factor [NeZero N] (w:List (Letter N)):
    mixed w=vacuum (cop (0:Config N) (centers w))*mixed ((relatives w).map Sum.inr):=by
  have hh:mixedBC w=vacuum (cop (0:Config N) (centers w)) • mixedBC ((relatives w).map Sum.inr):=by
    apply bc_ext;intro z
    rw [map_smul,ev_mixed,ev_mixed,fixed_factor,free_gap]
    rw [smul_eq_mul]
    apply congrArg (fun x:ℝ=>vacuum (cop (0:Config N) (centers w))*x)
    apply congrArg vacuum;simp [rop,List.map_map,op,Function.comp_def]
  rw [mixed,hh,map_smul];rfl
def e0:Spinor:=(1,0)
def e1:Spinor:=(0,1)
def basisP (i:Fin 2):Spinor:=if i=0 then e0 else e1
def embed (n:ℕ):M2CenterWeyl.Symb→ₐ[ℝ]S n:=aeval fun i=>cm Q (basisP i)
lemma center_create (p:Spinor):cm (Q (N:=N)) p=C p.1*cm Q e0+C p.2*cm Q e1:=by
  simp [cm,Q,e0,e1,diagF,field,Algebra.smul_def,algebraMap_eq,
    sum_add_distrib,←Finset.mul_sum];ring
lemma embed_q (p:Spinor):embed N (M2CenterWeyl.q p)=cm Q p:=by
  rw [center_create];simp [embed,M2CenterWeyl.q,basisP]
lemma cm_action (z:Config N) (p:Spinor) (u:S N):cm (left z) p u=cm Q p*u+cm (D z) p u:=by
  rw [cm_app,cm_app];simp [cm,left_apply,sum_add_distrib,Finset.sum_mul,smul_add,smul_mul_assoc]
lemma cm_DQ [NeZero N] (z:Config N) (p q:Spinor):cm (D z) p (cm Q q)=C (skew p q):=by
  have h:=congrArg (fun B:Op N=>B 1) (sum_comm_sum _ _ _ (D_comm_diag z) p q)
  simp only [br_eq,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
    cm_action,deriv_one,mul_one,add_zero,map_zero,sub_zero,one_mul,Algebra.smul_def,algebraMap_eq] at h
  change cm (D z) p (cm Q q)=skew p q • (1:S N) at h
  simpa [Algebra.smul_def,algebraMap_eq] using h
lemma cm_derivation (z:Config N) (p:Spinor) (u v:S N):
    cm (D z) p (u*v)=cm (D z) p u*v+u*cm (D z) p v:=by
  rw [cm_app,cm_app,cm_app]
  simp only [cm,leib,sum_add_distrib,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_add]
lemma diff_X (p:Spinor) (i:Fin 2):M2CenterWeyl.diff p (X i)=C (skew p (basisP i)):=by
  fin_cases i <;> simp [M2CenterWeyl.diff_apply,basisP,e0,e1,skew,pderiv_X,Pi.single_apply]
lemma embed_diff [NeZero N] (z:Config N) (p:Spinor) (x:M2CenterWeyl.Symb):
    cm (D z) p (embed N x)=embed N (M2CenterWeyl.diff p x):=by
  induction x using MvPolynomial.induction_on with
  | C a=>simp [embed,cm_app,cm,D_apply,M2CenterWeyl.diff_apply]
  | add f g hf hg=>simp only [map_add,hf,hg]
  | mul_X f i hf=>
    rw [map_mul,cm_derivation,hf,M2CenterWeyl.leib,map_add,map_mul,map_mul,diff_X]
    simp [embed,cm_DQ]
lemma embed_side [NeZero N] (z:Config N) (p:Spinor) (u:M2CenterWeyl.Symb):
    cm (left z) p (embed N u)=embed N (M2CenterWeyl.side 1 p u):=by
  rw [cm_action,embed_diff,M2CenterWeyl.action];simp [embed_q]
lemma center_word_state [NeZero N] (z:Config N) (w:List Spinor):
    cop z w 1=embed N ((w.map (M2CenterWeyl.side 1)).prod 1):=by
  induction w with
  | nil=>simp [cop]
  | cons p w ih=>
    change cm (left z) p (cop z w 1)=_
    rw [ih,embed_side];rfl
lemma cm_eval_zero (p:Spinor):aeval (fun _:Slot N=>(0:ℝ)) (cm Q p)=0:=by
  simp [cm,Q,diagF,field]
lemma embed_vac (v:M2CenterWeyl.Symb):aeval (fun _:Slot N=>(0:ℝ)) (embed N v)=MvPolynomial.constantCoeff v:=by
  induction v using MvPolynomial.induction_on with
  | C r=>simp [embed]
  | add f g hf hg=>simp only [map_add,hf,hg]
  | mul_X f i h=>simp only [map_mul,show embed N (X i)=cm Q (basisP i) by simp [embed],cm_eval_zero,constantCoeff_X,mul_zero]
theorem canonical_center [NeZero N] (z:Config N) (c:List Spinor):
    vacuum (cop z c)=M2CenterWeyl.tr ((c.map (M2CenterWeyl.side 1)).prod):=by
  change aeval (fun _:Slot N=>(0:ℝ)) (cop z c 1)=_
  rw [center_word_state,embed_vac];rfl
/-- All finite ranks, arbitrary slots/polarizations/interleavings. The free
twisted-Weyl trace is normalized to the same rank-independent propagator, and
the remaining factor is the actual normalized interacting gap integral. -/
theorem all_order_center [NeZero N] (w:List (Letter N)):
    mixed w=M2CenterWeyl.tr (((centers w).map (M2CenterWeyl.side 1)).prod)*
      expand ((relatives w).map Sum.inr) observed:=by
  rw [integrated_factor,canonical_center,literal_average]
lemma scale_square [NeZero N]:scale N*scale N=((N:ℝ))⁻¹:=by
  have hn:(N:ℝ)≠0:=by exact_mod_cast NeZero.ne N
  field_simp [hn];linear_combination scale_norm (N:=N)
lemma trace_mask (z:Config N) (p:Spinor):cm (left z) p=scale N • (mat z p).trace:=rfl
lemma relative_mask [NeZero N] (z:Config N) (f:Field N):
    remF (left z) f=left z f-
      (if f.i=f.j then ((N:ℝ)⁻¹) • (mat z f.p).trace else 0):=by
  rw [remF,trace_mask];by_cases h:f.i=f.j <;> simp [factor,h,smul_smul,scale_square]
lemma raise_poly (z:Config N):lift z (generic N).trace=(mat z e0).trace:=by
  unfold Matrix.trace Matrix.diag;simp [generic,mat,M,up,e0,lift_X]
def relMat (z:Config N):Mat N (Op N):=fun i j=>remF (left z) (up (i,j))
lemma actual_rel [NeZero N] (z:Config N) (k:ℕ):W z (rel N k)=
    ((relMat z)^k).trace:=by
  rw [W_lift];unfold rel trPower;rw [AddMonoidHom.map_trace]
  change (((strip (generic N))^k).map (lift z).toRingHom).trace=_
  rw [Matrix.map_pow];congr 2;apply Matrix.ext;intro i j
  unfold relMat
  rw [Matrix.map_apply,strip,Matrix.sub_apply,map_sub,Matrix.smul_apply,
      smul_eq_mul,map_mul,map_mul]
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw [AlgHom.commutes,raise_poly,relative_mask]
  by_cases h:i=j <;> simp [generic,lift_X,up,field,h,Matrix.one_apply,e0,Algebra.algebraMap_eq_smul_one]
lemma shift_strip {R:Type*} [CommRing R] [Algebra ℝ R] [NeZero N] (A:Mat N R) (t:R):
    strip (A+t • 1)=strip A:=by
  let a:=algebraMap ℝ R ((N:ℝ)⁻¹)
  have ha:a*(N:R)=1:=by
    change algebraMap ℝ R ((N:ℝ)⁻¹)*(N:R)=1
    rw [←map_natCast (algebraMap ℝ R) N,←map_mul,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N),map_one]
  rw [strip,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  change A+t • 1-(a*(A.trace+t*(N:R))) • 1=A-(a*A.trace) • 1
  rw [mul_add,show a*(t*(N:R))=t by rw [mul_left_comm,ha,mul_one],add_smul];abel
lemma rel_shift {R:Type*} [CommRing R] [Algebra ℝ R] [NeZero N] (A:Mat N R) (t:R) (k:ℕ):
    atMat (A+t • 1) (rel N k)=atMat A (rel N k):=by
  have h (B:Mat N R):atMat B (rel N k)=trPower B k:=by
    rw [rel,map_trPower];congr 1;apply Matrix.ext;intro i j;simp [generic,atMat]
  rw [h,h,trPower,shift_strip];rfl
def wt (i:Fin N):ℕ:=i.val+2
abbrev Lbl (n k:ℕ):={e:Fin n→₀ℕ // Finsupp.weight wt e=k}
abbrev Strict (n k:ℕ):={q:Parts (n+1) k // 1∉q.val.parts}
def relGrade (n k:ℕ):Submodule ℝ (P (n+1)):=
  (weightedHomogeneousSubmodule ℝ wt k).map (relative n).toLinearMap
def relB (n k:ℕ):Module.Basis (Lbl n k) ℝ (relGrade n k):=by
  apply Module.Basis.map _ (Submodule.equivMapOfInjective _ (relative_free n) _)
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact MvPolynomial.basisRestrictSupport ℝ {e:Fin n→₀ℕ | Finsupp.weight (wt:Fin n→ℕ) e=k}
def pad (e:Fin N→₀ℕ):Fin (N+1)→₀ℕ:=Finsupp.equivFunOnFinite.symm (Fin.cases 0 e)
lemma pad_weight (e:Fin N→₀ℕ):Finsupp.weight w (pad e)=Finsupp.weight wt e:=by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,pad,w,wt,Nat.add_assoc]
lemma pad_zero (e:Fin N→₀ℕ):pad e 0=0:=by simp [pad]
lemma pad_succ (e:Fin N→₀ℕ) (i:Fin N):pad e i.succ=e i:=by simp [pad]
def unpad (e:Fin (N+1)→₀ℕ):Fin N→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>e i.succ)
lemma pad_unpad (e:Fin (N+1)→₀ℕ) (he:e 0=0):pad (unpad e)=e:=by
  ext i;refine Fin.cases (by simp [he,pad_zero]) (fun j=>by simp [unpad,pad_succ]) i
lemma filter_one {k:ℕ} (e:Labels (N+1) k):
    1∉(partsOf (N+1) k e).val.parts ↔ e.val 0=0:=by
  change (1∉(Finsupp.toMultiset e.val).map w) ↔ _
  constructor
  · intro h;by_contra hn
    exact h (Multiset.mem_map.mpr ⟨0,(Finsupp.mem_toMultiset _ _).mpr (Finsupp.mem_support_iff.mpr hn),rfl⟩)
  · rintro he h;obtain ⟨i,hi,hw⟩:=Multiset.mem_map.mp h
    have iz:i=0:=by apply Fin.ext;change i.val+1=1 at hw;change i.val=0;omega
    subst i;exact Finsupp.mem_support_iff.mp ((Finsupp.mem_toMultiset _ _).mp hi) he
def relativeParts (n k:ℕ):Lbl n k≃Strict n k:=by
  let u:Lbl n k≃{e:Labels (n+1) k // e.val 0=0}:={
    toFun:=fun e=>⟨⟨pad e.val,(pad_weight _).trans e.property⟩,pad_zero _⟩
    invFun:=fun e=>⟨unpad e.val.val,by rw [←pad_weight,pad_unpad _ e.property,e.val.property]⟩
    left_inv:=by intro e;apply Subtype.ext;ext i;simp [unpad,pad_succ]
    right_inv:=by intro e;apply Subtype.ext;apply Subtype.ext;exact pad_unpad _ e.property}
  exact u.trans ((partitionEquiv (n+1) k).subtypeEquiv (fun e=>(filter_one e).symm))
/-- The center-free protected trace sector has precisely one independent
generator in degrees 2,...,N and the multiplicities of partitions without ones. -/
theorem relative_hilbert (n k:ℕ):Module.finrank ℝ (relGrade n k)=Nat.card (Strict n k):=by
  rw [Module.finrank_eq_nat_card_basis (relB n k)];exact Nat.card_congr (relativeParts n k)
lemma rel_hom (n k:ℕ):(rel n k).IsHomogeneous k:=by
  apply IsHomogeneous.sum;intro i _;exact pow_hom n k i i
lemma real_grade (n k:ℕ) (f:P (n+1)):f∈relGrade n k ↔
    f∈(relative n).range ∧ f.IsHomogeneous k:=by
  have mono (e:Fin n→₀ℕ) (c:ℝ):
      (relative n (monomial e c)).IsHomogeneous (Finsupp.weight wt e):=by
    rw [relative,aeval_monomial];apply IsHomogeneous.C_mul
    have h:=IsHomogeneous.prod e.support (fun i=>(rel (n+1) (i.val+2))^(e i))
      (fun i=>wt i*(e i)) (fun i _=>(rel_hom (n+1) (i.val+2)).pow _)
    simpa [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod,mul_comm,smul_eq_mul] using h
  constructor
  · rintro ⟨u,hu,rfl⟩;refine ⟨⟨u,rfl⟩,?_⟩
    change u.IsWeightedHomogeneous wt k at hu
    induction hu using IsWeightedHomogeneous.induction_on with
    | zero=>rw [map_zero];exact isHomogeneous_zero _ _ _
    | add a b _ _ ha hb=>rw [map_add];exact ha.add hb
    | monomial e c h=>exact h ▸ mono e c
  · rintro ⟨⟨u,rfl⟩,hu⟩
    refine ⟨weightedHomogeneousComponent wt k u,weightedHomogeneousComponent_mem _ _ _,?_⟩
    change relative _ _=_
    rw [←homogeneousComponent_eq_self hu]
    conv_rhs=>rw [u.as_sum,map_sum,map_sum]
    conv_lhs=>rw [u.as_sum,map_sum,map_sum]
    apply sum_congr rfl;intro e _
    change relative n (weightedHomogeneousComponent wt k (monomial e (u.coeff e)))=
      homogeneousComponent k (relative n (monomial e (u.coeff e)))
    rw [homogeneousComponent_of_mem (mono e (u.coeff e)),
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial wt e (u.coeff e) rfl)]
    split_ifs <;>simp
lemma center_range (n:ℕ) {f:P (n+1)} (hf:f∈(trAlg (n+1)).range):
    centerMap (n+1) f∈(relative n).range:=by
  obtain ⟨u,rfl⟩:=hf
  change ((centerMap (n+1)).comp (trAlg (n+1))) u∈_
  apply generated ((centerMap (n+1)).comp (trAlg (n+1))) (relative n).range _ ⟨u,rfl⟩
  intro i;simp only [AlgHom.comp_apply,trAlg,aeval_X,centerMap_p];exact rel_mem ..
lemma at_center (A:Mat N ℝ) (f:P N):atMat A (centerMap N f)=atMat (strip A) f:=by
  have he:(atMat A).comp (centerMap N)=atMat (strip A):=by
    apply MvPolynomial.algHom_ext;intro c
    simp only [AlgHom.comp_apply,centerMap,atMat,aeval_X]
    have h:=congrArg (fun B:Mat N ℝ=>B c.1 c.2) (map_strip (atMat A) (generic N))
    have hA:(generic N).map (atMat A)=A:=by apply Matrix.ext;intro i j;simp [atMat,generic]
    rw [hA] at h;exact h
  exact DFunLike.congr_fun he f
/-- Intrinsic characterization INSIDE the full gauge-trace algebra: its
translation-invariant part is exactly the relative protected ring. -/
theorem translation_iff (n:ℕ) {f:P (n+1)} (hf:f∈(trAlg (n+1)).range):
    f∈(relative n).range ↔ ∀A:Mat (n+1) ℝ,∀t:ℝ,atMat (A+t • 1) f=atMat A f:=by
  constructor
  · rintro ⟨u,rfl⟩ A t
    have he:(atMat (A+t • 1)).comp (relative n)=(atMat A).comp (relative n):=by
      apply MvPolynomial.algHom_ext;intro i;simp only [AlgHom.comp_apply,relative,aeval_X,rel_shift]
    exact DFunLike.congr_fun he u
  · intro ha
    have he:centerMap (n+1) f=f:=by
      apply MvPolynomial.funext;intro x
      let A:Mat (n+1) ℝ:=fun i j=>x (i,j)
      change atMat A (centerMap (n+1) f)=atMat A f
      rw [at_center,strip,sub_eq_add_neg,←neg_smul];apply ha
    exact he ▸ center_range n hf
#print axioms all_order_center
#print axioms actual_rel
#print axioms relative_hilbert
#print axioms translation_iff
#print axioms relative_gram
end
end AdS4CFT3.M2FiniteCenter

