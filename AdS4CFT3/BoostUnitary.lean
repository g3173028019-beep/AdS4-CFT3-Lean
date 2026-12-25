import AdS4CFT3.BoostAnalytic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast

/-! # Actual unitary local boost exponentials
The proof rearranges an absolutely convergent two-variable matrix element.
Skewness plus the finite binomial sum produces the *difference* of the
two rapidities, with no self-adjointness assumption. -/
namespace AdS4CFT3.BoostUnitary
open HilbertPackets BoostBounds BoostAnalytic Filter
open scoped Topology BigOperators InnerProductSpace
noncomputable section

abbrev H (d : Dimension) := UniformSpace.Completion (Boundary d)
def T (d : Dimension) (i : Fin 3) (a : ℂ) := gen d i a (-(starRingEnd ℂ a))
def small (t : ℝ) : Prop := 2*|t|<1
theorem small_zero : small 0 := by norm_num [small]
theorem small_neg {t : ℝ} (ht : small t) : small (-t) := by simpa [small] using ht

theorem skew (d : Dimension) (i : Fin 3) (a : ℂ) (p q : Boundary d) :
    inner ℂ (T d i a p) q= -inner ℂ p (T d i a q) := by
  change inner ℂ (a • P d i p+(-(starRingEnd ℂ a)) • K d i p) q=
    -inner ℂ p (a • P d i q+(-(starRingEnd ℂ a)) • K d i q)
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Padj,Kadj,map_neg,
    RingHomCompTriple.comp_apply,RingHom.id_apply]
  ring

theorem skew_pow (d : Dimension) (i : Fin 3) (a : ℂ) (p q : Boundary d) (m n : ℕ) :
    inner ℂ ((T d i a^m) p) ((T d i a^n) q)=(-1:ℂ)^m*inner ℂ p ((T d i a^(m+n)) q) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (T d i a) m,mul_apply_eq_comp,skew,←mul_apply_eq_comp (T d i a) (T d i a^n),←pow_succ',ih]
    rw [show m+(n+1)=m+1+n by omega,pow_succ (-1:ℂ) m];ring

def coeff (t : ℝ) (n : ℕ) : ℂ := (t:ℂ)^n/n.factorial

theorem coeff_add (s t : ℝ) (n : ℕ) :
    (∑ kl∈Finset.antidiagonal n,coeff s kl.1*coeff t kl.2)=coeff (s+t) n := by
  unfold coeff
  rw [Complex.ofReal_add,add_pow',Finset.sum_div]
  apply Finset.sum_congr rfl
  intro kl hkl
  have he := Finset.mem_antidiagonal.mp hkl
  rw [nsmul_eq_mul,←he,Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

def v (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p : Boundary d) (n : ℕ) : H d :=
  term d (T d i a) (t:ℂ) p n
def E (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p : Boundary d) : H d :=
  ∑' n,v d i a t p n

theorem abs_v (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t)
    (p : Boundary d) : Summable (fun n=>‖v d i a t p n‖) := by
  apply absolute d i ha
  · simpa using ha
  · simpa [small,Complex.norm_real,Real.norm_eq_abs] using ht

theorem E_zero (d : Dimension) (i : Fin 3) (a : ℂ) (p : Boundary d) :
    E d i a 0 p=(↑p:H d) := by
  unfold E
  rw [tsum_eq_single 0]
  · simp [v,term]
  · intro n hn;simp [v,term,zero_pow hn]

theorem inner_term (d : Dimension) (i : Fin 3) (a : ℂ) (s t : ℝ) (p q : Boundary d) (m n : ℕ) :
    inner ℂ (v d i a s p m) (v d i a t q n)=
    (coeff (-s) m*coeff t n)*inner ℂ p ((T d i a^(m+n)) q) := by
  change inner ℂ (coeff s m • (↑((T d i a^m) p):H d)) (coeff t n • (↑((T d i a^n) q):H d))=_
  rw [inner_smul_left,inner_smul_right,UniformSpace.Completion.inner_coe,skew_pow]
  simp only [coeff,map_div₀,map_pow,map_natCast,Complex.conj_ofReal,Complex.ofReal_neg]
  rw [show -(s:ℂ)=(-1:ℂ)*(s:ℂ) by ring,mul_pow]
  ring

private theorem diagonal {f : ℕ×ℕ→ℂ} (hf : Summable f) :
    (∑' x,f x)=∑' n, ∑ kl∈Finset.antidiagonal n,f kl := by
  let e : (Σ n:ℕ, (Finset.antidiagonal n : Finset (ℕ×ℕ))) ≃ ℕ×ℕ := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hs : Summable fun z=>f (e z) := e.summable_iff.mpr hf
  rw [←e.tsum_eq f,hs.tsum_sigma]
  apply tsum_congr;intro n
  rw [tsum_fintype]
  change (∑ b : (Finset.antidiagonal n : Finset (ℕ×ℕ)), f b.val)=_
  exact Finset.sum_finset_coe f _

private theorem double_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f g : ℕ→V} (hf : Summable (fun n=>‖f n‖)) (hg : Summable (fun n=>‖g n‖)) :
    inner ℂ (∑' m,f m) (∑' n,g n) =
      ∑' k, ∑ kl∈Finset.antidiagonal k,inner ℂ (f kl.1) (g kl.2) := by
  let h : ℕ×ℕ→ℂ := fun x=>inner ℂ (f x.1) (g x.2)
  have hs : Summable h := (hf.mul_of_nonneg hg (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).of_norm_bounded
    (fun x=>norm_inner_le_norm _ _)
  rw [←diagonal (f:=h) hs,hs.tsum_prod]
  change (innerSLFlip ℂ (∑' n,g n)) (∑' m,f m)=_
  rw [(innerSLFlip ℂ _).map_tsum hf.of_norm]
  apply tsum_congr;intro m
  exact (innerSL ℂ (f m)).map_tsum hg.of_norm

/-- Matrix-element addition law on the dense domain. -/
theorem matrix (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s t : ℝ}
    (hs : small s) (ht : small t) (hst : small (t-s)) (p q : Boundary d) :
    inner ℂ (E d i a s p) (E d i a t q)=inner ℂ (↑p:H d) (E d i a (t-s) q) := by
  unfold E
  rw [double_inner (abs_v d i ha hs p) (abs_v d i ha ht q)]
  change _=(innerSL ℂ (↑p:H d)) (∑' n,v d i a (t-s) q n)
  rw [(innerSL ℂ _).map_tsum (abs_v d i ha hst q).of_norm]
  apply tsum_congr;intro n
  change _=inner ℂ (↑p:H d) (coeff (t-s) n • (↑((T d i a^n) q):H d))
  rw [inner_smul_right,UniformSpace.Completion.inner_coe]
  calc
    _ = ∑ kl∈Finset.antidiagonal n, (coeff (-s) kl.1 * coeff t kl.2)*inner ℂ p ((T d i a^n) q) := by
      apply Finset.sum_congr rfl;intro kl hkl;rw [inner_term,Finset.mem_antidiagonal.mp hkl]
    _ = _ := by rw [←Finset.sum_mul,coeff_add,show -s+t=t-s by ring]

theorem core_inner (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t)
    (p q : Boundary d) : inner ℂ (E d i a t p) (E d i a t q)=inner ℂ p q := by
  have h:=matrix d i ha ht ht (by simpa using small_zero) p q
  simpa only [sub_self,E_zero,UniformSpace.Completion.inner_coe] using h

theorem v_add (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p q : Boundary d) (n : ℕ) :
    v d i a t (p+q) n=v d i a t p n+v d i a t q n := by
  simp only [v,term,map_add,UniformSpace.Completion.coe_add,smul_add]
theorem v_smul (d : Dimension) (i : Fin 3) (a : ℂ) (t : ℝ) (p : Boundary d) (c : ℂ) (n : ℕ) :
    v d i a t (c • p) n=c • v d i a t p n := by
  simp only [v,term,map_smul,UniformSpace.Completion.coe_smul,smul_smul];rw [mul_comm]

def coreLinear (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) :
    Boundary d →ₗ[ℂ] H d where
  toFun := E d i a t
  map_add' p q := by
    simp only [E,v_add];exact (abs_v d i ha ht p).of_norm.tsum_add (abs_v d i ha ht q).of_norm
  map_smul' c p := by
    simp only [E,v_smul,RingHom.id_apply];exact (abs_v d i ha ht p).of_norm.tsum_const_smul c

def coreIso (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) :
    Boundary d →ₗᵢ[ℂ] H d where
  __ := coreLinear d i ha ht
  norm_map' p := by
    have hh := congrArg RCLike.re (core_inner d i ha ht p p)
    rw [←norm_sq_eq_re_inner (𝕜:=ℂ),←norm_sq_eq_re_inner (𝕜:=ℂ)] at hh
    change ‖E d i a t p‖=‖p‖
    nlinarith [norm_nonneg (E d i a t p),norm_nonneg p]

def localIso (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) :
    H d →ₗᵢ[ℂ] H d := (coreIso d i ha ht).fromCompletion

theorem local_core (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {t : ℝ} (ht : small t) (p : Boundary d) :
    localIso d i ha ht (↑p:H d)=E d i a t p := (coreIso d i ha ht).fromCompletion_apply_coe p

theorem completed_matrix (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s t : ℝ}
    (hs : small s) (ht : small t) (hst : small (t-s)) (x y : H d) :
    inner ℂ (localIso d i ha hs x) (localIso d i ha ht y)=inner ℂ x (localIso d i ha hst y) := by
  refine UniformSpace.Completion.induction_on₂ (p:=fun x y:H d=>inner ℂ (localIso d i ha hs x) (localIso d i ha ht y)=inner ℂ x (localIso d i ha hst y)) x y ?_ ?_
  · exact isClosed_eq (((localIso d i ha hs).continuous.comp continuous_fst).inner ((localIso d i ha ht).continuous.comp continuous_snd))
      (continuous_fst.inner ((localIso d i ha hst).continuous.comp continuous_snd))
  · intro p q;simp only [local_core];exact matrix d i ha hs ht hst p q

theorem local_zero (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (x : H d) :
    localIso d i ha small_zero x=x := by
  refine UniformSpace.Completion.induction_on (p:=fun x:H d=>localIso d i ha small_zero x=x) x (isClosed_eq (localIso d i ha small_zero).continuous continuous_id) ?_
  intro p;rw [local_core,E_zero]

theorem local_adj (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s : ℝ}
    (hs : small s) (x y : H d) : inner ℂ (localIso d i ha hs x) y=inner ℂ x (localIso d i ha (small_neg hs) y) := by
  have h:=completed_matrix d i ha hs small_zero (by simpa using small_neg hs) x y
  simpa only [local_zero,zero_sub] using h

theorem local_add (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s t : ℝ}
    (hs : small s) (ht : small t) (hst : small (s+t)) (y : H d) :
    localIso d i ha hs (localIso d i ha ht y)=localIso d i ha hst y := by
  apply ext_inner_left ℂ;intro x
  have hm := completed_matrix d i ha (small_neg hs) ht (by simpa only [sub_neg_eq_add,add_comm t s] using hst) x y
  have had := local_adj d i ha (small_neg hs) x (localIso d i ha ht y)
  simpa only [neg_neg,sub_neg_eq_add,add_comm t s] using (had.symm.trans hm)

theorem local_inverse (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s : ℝ}
    (hs : small s) (x : H d) : localIso d i ha hs (localIso d i ha (small_neg hs) x)=x := by
  have h:=local_add d i ha hs (small_neg hs) (by simpa using small_zero) x
  simpa only [add_neg_cancel,local_zero] using h

/-- The local exponential is onto, and hence a bona fide unitary, not
merely a norm-preserving map on an unfinished algebraic domain. -/
def unitary (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {s : ℝ} (hs : small s) :
    H d ≃ₗᵢ[ℂ] H d := LinearIsometryEquiv.ofSurjective (localIso d i ha hs)
      (fun x=>⟨localIso d i ha (small_neg hs) x,local_inverse d i ha hs x⟩)

#print axioms unitary
#print axioms local_add

#print axioms matrix
#print axioms core_inner
end
end AdS4CFT3.BoostUnitary
