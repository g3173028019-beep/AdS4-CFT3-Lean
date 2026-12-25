import AdS4CFT3.M2CenterFactor
/-! # Actual full-matrix trace insertions for two M2 branes
Restores the center of mass before forming traces. Each insertion is literally the
trace of a power of the original two-by-two color matrix in an orthonormal basis. -/
namespace AdS4CFT3.M2FullTraces
noncomputable section
open GaussianWickQuadratic MvPolynomial Matrix Finset M2CenterFactor
open MesonPolarization (Spinor)
open M2OrderedChannels (site)
open M2OrderedTransfer (Site)
open scoped BigOperators
abbrev Mat (S:Type*) :=Matrix (Fin 2) (Fin 2) S
section ScalarMatrix
variable {S:Type*} [CommRing S]
lemma even_pow (B:Mat S) (t:S) (ht:B^2=t • (1:Mat S)) (l:ℕ):
    B^(2*l)=t^l • (1:Mat S):=by rw [pow_mul,ht,smul_pow,one_pow]
lemma trace_hom_power (B:Mat S) (t:S) (ht:B^2=t • (1:Mat S)) (h0:B.trace=0) (j:ℕ):
    (B^j).trace=if j%2=0 then 2*t^(j/2) else 0:=by
  by_cases hj:j%2=0
  · rw [if_pos hj,show B^j=B^(2*(j/2)) by congr 1;omega,even_pow B t ht,trace_smul,trace_one]
    simp [mul_comm]
  · rw [if_neg hj,show B^j=B^(2*(j/2)+1) by congr 1;omega,pow_succ,even_pow B t ht,smul_one_mul,trace_smul,h0,smul_zero]
def piece (u t:S) (k j:ℕ):S:=
  if j%2=0 then 2*(k.choose j:S)*u^(k-j)*t^(j/2) else 0
theorem shifted_trace (B:Mat S) (u t:S) (hB:B^2=t • (1:Mat S)) (h0:B.trace=0) (k:ℕ):
    ((B+u • 1)^k).trace=∑j∈range (k+1),piece u t k j:=by
  have hc:Commute B (u • (1:Mat S)):=by
    show B*(u • 1)=(u • 1)*B;rw [mul_smul_one,smul_one_mul]
  rw [hc.add_pow,trace_sum]
  apply sum_congr rfl;intro j _
  have natId:(k.choose j:Mat S)=(k.choose j:S) • (1:Mat S):=by
    rw [←Algebra.algebraMap_eq_smul_one];simp
  rw [natId,smul_pow,one_pow,mul_smul_one,mul_smul_one,trace_smul,trace_smul,trace_hom_power B t hB h0]
  by_cases hj:j%2=0 <;> simp [piece,hj] <;> ring
end ScalarMatrix
variable {n m:ℕ}
abbrev Whole (n:ℕ):=P (Fin n⊕Site n)
def u (i:Fin n):Whole n:=X (Sum.inl i)
def color (i:Fin n) (a:Fin 3):Whole n:=X (Sum.inr (i,a))
def t (i:Fin n):Whole n:=R (site i)
def v:ℝ:=(Real.sqrt 2)⁻¹
def B (i:Fin n):Mat (Whole n):=
  !![color i 0,C (Real.sqrt 2)*color i 1;C (Real.sqrt 2)*color i 2,-color i 0]
def raw (i:Fin n):Mat (Whole n):=(C v:Whole n) • (B i+u i • 1)
lemma root_sq : (C (Real.sqrt 2):Whole n)^2=2:=by
  rw [←map_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];exact map_ofNat C 2
lemma b_scalar (i:Fin n):(B i)^2=t i • (1:Mat (Whole n)):=by
  apply Matrix.ext;intro a b;fin_cases a <;> fin_cases b <;>
    simp [B,t,site,R,pow_two,Matrix.mul_apply,Fin.sum_univ_two,color,map_ofNat] <;>
    ring_nf <;> simp [root_sq] <;> ring
lemma tr_b (i:Fin n):(B i).trace=0:=by simp [B,Matrix.trace_fin_two]
theorem raw_entries (i:Fin n):
    raw i 0 0=C v*(u i+color i 0) ∧ raw i 1 1=C v*(u i-color i 0) ∧
    raw i 0 1=color i 1 ∧ raw i 1 0=color i 2:=by
  have h : (C v:Whole n)*C (Real.sqrt 2)=1:=by rw [←map_mul];simp [v]
  simp [raw,B,←mul_assoc,h,add_comm,sub_eq_add_neg]
abbrev Choice (k:ℕ):= {j:Fin (k+1) // j.val%2=0}
def uc (k:ℕ) (j:Choice k):ℕ:=k-j.val.val
def rc {k:ℕ} (j:Choice k):ℕ:=j.val.val/2
def amp (k:ℕ) (j:Choice k):ℝ:=2*v^k*(k.choose j.val.val:ℝ)
lemma balance (k:ℕ) (j:Choice k):uc k j+2*rc j=k:=by
  have h:=j.property;have hd:=j.val.isLt;unfold uc rc;omega
theorem one_trace (i:Fin n) (k:ℕ):((raw i)^k).trace=
    ∑j:Choice k,C (amp k j)*(u i)^(uc k j)*(t i)^(rc j):=by
  rw [raw,smul_pow,trace_smul,shifted_trace (B i) (u i) (t i) (b_scalar i) (tr_b i)]
  simp only [smul_eq_mul,mul_sum,←Fin.sum_univ_eq_sum_range]
  let g (j:Fin (k+1)):Whole n:=C (2*v^k*(k.choose j.val:ℝ))*
      (u i)^(k-j.val)*(t i)^(j.val/2)
  calc
    _=∑j:Fin (k+1),if j.val%2=0 then g j else 0:=by
      apply sum_congr rfl;intro j _;by_cases h:j.val%2=0 <;> simp [piece,g,h,map_ofNat] <;> ring
    _=∑j:Choice k,g j.val:=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _=_:=rfl
section Covariance
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def pair (V:Matrix ι ι ℝ) (x y:P ι):ℝ:=wick V 1 (x*y)
lemma pair_add_left (V:Matrix ι ι ℝ) (x y z:P ι):pair V (x+y) z=pair V x z+pair V y z:=by simp [pair,add_mul]
lemma pair_add_right (V:Matrix ι ι ℝ) (x y z:P ι):pair V x (y+z)=pair V x y+pair V x z:=by simp [pair,mul_add]
lemma pair_sub_left (V:Matrix ι ι ℝ) (x y z:P ι):pair V (x-y) z=pair V x z-pair V y z:=by simp [pair,sub_mul]
lemma pair_sub_right (V:Matrix ι ι ℝ) (x y z:P ι):pair V x (y-z)=pair V x y-pair V x z:=by simp [pair,mul_sub]
lemma pair_scale_left (V:Matrix ι ι ℝ) (c:ℝ) (x y:P ι):pair V (C c*x) y=c*pair V x y:=by rw [pair,mul_assoc,wick_Cmul,pair]
lemma pair_scale_right (V:Matrix ι ι ℝ) (c:ℝ) (x y:P ι):pair V x (C c*y)=c*pair V x y:=by rw [pair,mul_left_comm,wick_Cmul,pair]
lemma pair_X (V:Matrix ι ι ℝ) (hV:V.IsSymm) (i j:ι):pair V (X i) (X j)=V i j:=by
  rw [pair,show (1:ℕ)=0+1 by rfl,ibp V hV,dir_X,wick0];simp
end Covariance
def propagator (p:Fin n→Spinor) (h:ℝ) (i j:Fin n) (a b c d:Fin 2):ℝ:=
  if c=b ∧ d=a then M2OrderedTransfer.off p (if a=b then 0 else if a=0 then h else -h) i j else 0
lemma v_sq : v^2=(1:ℝ)/2:=by
  unfold v;rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];norm_num
/-- The four actual original matrix elements have precisely the reverse-double-line
mirror propagator, including both off-diagonal gap signs and erased center/relative
cross contractions. -/
theorem raw_covariance (p:Fin n→Spinor) (h:ℝ) (i j:Fin n) (a b c d:Fin 2):
    pair (fullCov p h) (raw i a b) (raw j c d)=propagator p h i j a b c d:=by
  obtain ⟨a₀,a₁,a₂,a₃⟩:=raw_entries i
  obtain ⟨b₀,b₁,b₂,b₃⟩:=raw_entries j
  have hv:(fullCov p h).IsSymm:=block_sym (center_sym p) (M2OrderedTransfer.sym_cov p h)
  have ll (i j:Fin n):fullCov p h (.inl i) (.inl j)=M2OrderedTransfer.off p 0 i j:=rfl
  have lr (i:Fin n) (j:Site n):fullCov p h (.inl i) (.inr j)=0:=rfl
  have rl (i:Site n) (j:Fin n):fullCov p h (.inr i) (.inl j)=0:=rfl
  have rr (i j:Site n):fullCov p h (.inr i) (.inr j)=M2OrderedTransfer.cov p h i j:=rfl
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num <;>
    simp only [a₀,a₁,a₂,a₃,b₀,b₁,b₂,b₃,pair_scale_left,pair_scale_right,pair_sub_left,
      pair_sub_right,pair_add_left,pair_add_right,color,u,pair_X _ hv,ll,lr,rl,rr] <;>
    norm_num [propagator,M2OrderedTransfer.cov,M2RankTwoNonextremal.dual,
      M2RankTwoNonextremal.charge] <;> ring_nf <;> simp [v_sq] <;> ring
abbrev Choices (k:Fin m→ℕ):= (a:Fin m)→Choice (k a)
def slots (is:Fin m→Fin n) (power:Fin m→ℕ):List (Fin n):=
  (List.ofFn (fun i=>List.replicate (power i) (is i))).flatten
lemma slots_prod {A:Type*} [CommMonoid A] (is:Fin m→Fin n) (power:Fin m→ℕ) (f:Fin n→A):
    ((slots is power).map f).prod=∏i,(f (is i))^(power i):=by
  simp [slots,List.map_flatten,List.prod_flatten,List.map_ofFn,List.prod_ofFn,Function.comp_def]
lemma slots_len (is:Fin m→Fin n) (power:Fin m→ℕ):(slots is power).length=∑i,power i:=by
  simp [slots,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
def centers (is:Fin m→Fin n) {k:Fin m→ℕ} (σ:Choices k):=slots is (fun a=>uc (k a) (σ a))
def relatives (is:Fin m→Fin n) {k:Fin m→ℕ} (σ:Choices k):=slots is (fun a=>rc (σ a))
def weight {k:Fin m→ℕ} (σ:Choices k):ℝ:=∏a,amp (k a) (σ a)
def productTraces (is:Fin m→Fin n) (k:Fin m→ℕ):Whole n:=
  ∏a,((raw (is a))^(k a)).trace
theorem degree_balance (is:Fin m→Fin n) {k:Fin m→ℕ} (σ:Choices k):
    (centers is σ).length+2*(relatives is σ).length=∑a,k a:=by
  simp only [centers,relatives,slots_len,mul_sum,←sum_add_distrib,balance]
theorem full_expansion (is:Fin m→Fin n) (k:Fin m→ℕ):
    productTraces is k=∑σ:Choices k,C (weight σ)*separated (centers is σ) (relatives is σ):=by
  unfold productTraces
  simp_rw [one_trace]
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro σ _
  unfold separated word centers relatives weight
  simp only [slots_prod,map_prod,map_pow,prod_mul_distrib]
  simp [L,R,u,t,mul_assoc]
open M2RankTwoWick (average)
def fullCorrelator (p:Fin n→Spinor) (is:Fin m→Fin n) (k:Fin m→ℕ):ℝ:=
  average (fun h=>normalized (fullCov p h) (∑a,k a) (productTraces is k))
theorem fixed_expansion (p:Fin n→Spinor) (h:ℝ) (is:Fin m→Fin n) (k:Fin m→ℕ):
    normalized (fullCov p h) (∑a,k a) (productTraces is k)=
      ∑σ:Choices k,(weight σ*centerMoment p (centers is σ))*
        wick (M2OrderedTransfer.cov p h) (relatives is σ).length ((relatives is σ).map site).prod:=by
  rw [full_expansion]
  let f:=normalized (fullCov p h) (∑a,k a)
  have fs : f (∑σ:Choices k,C (weight σ)*separated (centers is σ) (relatives is σ))=
      ∑σ:Choices k,weight σ*f (separated (centers is σ) (relatives is σ)):=by
    by_cases he:(∑a,k a)%2=0 <;> simp [f,normalized,he,wick_Cmul]
  change f _=_
  rw [fs];apply sum_congr rfl;intro σ _
  dsimp only [f]
  rw [←degree_balance is σ,fixed_factor];ring
/-! Integrability comes from the previously integrated interacting radial determinant, not
from treating its noncompact gap measure as a formal trace. -/
theorem full_product_factor (p:Fin n→Spinor) (is:Fin m→Fin n) (k:Fin m→ℕ):
    fullCorrelator p is k=∑σ:Choices k,weight σ*centerMoment p (centers is σ)*
      M2OrderedChannels.obs p (relatives is σ):=by
  unfold fullCorrelator
  simp_rw [fixed_expansion]
  exact (M2RankTwoNonextremal.average_sum univ _ _ (fun σ _=>rel_integrable p (relatives is σ))).2
/-- Every product of (single- or multi-)trace insertions, including odd local powers,
equals an explicit finite sum of free-center pairings times the independently
constructed noncommutative central-quotient trace at Casimir minus one. -/
theorem full_ordered_algebra (p:Fin n→Spinor) (is:Fin m→Fin n) (k:Fin m→ℕ):
    fullCorrelator p is k=∑σ:Choices k,weight σ*centerMoment p (centers is σ)*
      (4^(relatives is σ).length*MesonExtremalOPE.tr 0
        (MesonPolarization.ordered 0 ((M2OrderedChannels.lab (inventory (relatives is σ))).map p))):=by
  rw [full_product_factor];simp_rw [obs_algebra]
#print axioms raw_covariance
#print axioms full_ordered_algebra
end
end AdS4CFT3.M2FullTraces
