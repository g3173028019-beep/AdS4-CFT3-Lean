import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-!
# Arbitrary-rank color-edge Gram of opposite-null closed trace words

Each trace permutation orders the oriented color edges of a
literal matrix trace word. Symmetrizing the edge tensor over
all slot permutations accounts for every bosonic cross Wick
sewing. The resulting finite feature space is a genuine
Gram factorization for any permutation-invariant positive
edge weight, with the exact finite rank radical. The physical
localized RN-free ABJM weight and original graph identification
are supplied separately, not inferred from this algebra alone.
-/
noncomputable section
open scoped Classical
open Finset Complex
namespace AdS4CFT3.M2AllRankTraceGram

abbrev TraceType (n:ℕ):=Equiv.Perm (Fin n)
abbrev Coloring (N n:ℕ):=Fin n→Fin N
abbrev EdgeWord (N n:ℕ):=Fin n→Fin N × Fin N

variable {N n:ℕ}

def edgeWord (s:TraceType n) (u:Coloring N n):EdgeWord N n:=
  fun i=>(u i,u (s i))

def symCount (u v:EdgeWord N n):ℝ:=
  ∑p:TraceType n,if u ∘ p=v then 1 else 0

def traceFeature (s:TraceType n) (v:EdgeWord N n):ℝ:=
  ∑u:Coloring N n,symCount (edgeWord s u) v

lemma symCount_perm (u v:EdgeWord N n) (p:TraceType n):
    symCount u (v ∘ p)=symCount u v:=by
  unfold symCount
  let E:TraceType n≃TraceType n:=Equiv.mulRight p
  rw [←Equiv.sum_comp E]
  apply sum_congr rfl
  intro q _
  have H:((u ∘ (E q))=(v ∘ p))↔u ∘ q=v:=by
    constructor
    · intro U
      funext i
      have J:=congrFun U (p.symm i)
      change u ((q*p) (p.symm i))=v (p (p.symm i)) at J
      simpa only [Equiv.Perm.mul_apply,p.apply_symm_apply,Function.comp_apply] using J
    · intro U
      funext i
      have J:=congrFun U (p i)
      exact J
  simp only [H]

lemma trace_feature_perm (s:TraceType n) (v:EdgeWord N n) (p:TraceType n):
    traceFeature s (v ∘ p)=traceFeature s v:=by
  unfold traceFeature
  exact sum_congr rfl (fun u _=>symCount_perm (edgeWord s u) v p)

lemma sym_count_sum (u:EdgeWord N n) (g:EdgeWord N n→ℝ):
    ∑v:EdgeWord N n,symCount u v*g v=∑p:TraceType n,g (u ∘ p):=by
  unfold symCount
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_eq_single (u ∘ p)]
  · simp
  · intro v _ N
    simp [Ne.symm N]
  · simp

def sewnPair (W:EdgeWord N n→ℝ) (s t:TraceType n):ℝ:=
  ∑u:Coloring N n,W (edgeWord s u)*traceFeature t (edgeWord s u)

theorem sewn_pair_is_feature_gram (W:EdgeWord N n→ℝ)
    (I:∀v (p:TraceType n),W (v ∘ p)=W v) (s t:TraceType n):
    (n.factorial:ℝ)*sewnPair (N:=N) W s t=
      ∑v:EdgeWord N n,W v*traceFeature s v*traceFeature t v:=by
  symm
  calc
    _=∑v:EdgeWord N n,∑u:Coloring N n,
        symCount (edgeWord s u) v*(W v*traceFeature t v):=by
      apply sum_congr rfl
      intro v _
      rw [traceFeature,Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro u _
      ring
    _=∑u:Coloring N n,∑v:EdgeWord N n,
        symCount (edgeWord s u) v*(W v*traceFeature t v):=sum_comm
    _=∑u:Coloring N n,∑p:TraceType n,W (edgeWord s u ∘ p)*traceFeature t (edgeWord s u ∘ p):=by
      exact sum_congr rfl (fun u _=>sym_count_sum _ _)
    _=(n.factorial:ℝ)*sewnPair W s t:=by
      simp only [I,trace_feature_perm,sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,sewnPair,mul_sum]

def coefficientVector (a:TraceType n→ℂ) (v:EdgeWord N n):ℂ:=
  ∑s:TraceType n,a s*(traceFeature s v:ℂ)
def finitePairing (W:EdgeWord N n→ℝ) (a b:TraceType n→ℂ):ℂ:=
  ∑s:TraceType n,∑t:TraceType n,star (a s)*b t*(sewnPair W s t:ℂ)

theorem actual_feature_factor (W:EdgeWord N n→ℝ)
    (I:∀v (p:TraceType n),W (v ∘ p)=W v) (a b:TraceType n→ℂ):
    (n.factorial:ℂ)*finitePairing W a b=
      ∑v:EdgeWord N n,(W v:ℂ)*star (coefficientVector a v)*coefficientVector b v:=by
  have H(s t:TraceType n):(n.factorial:ℂ)*(sewnPair W s t:ℂ)=
      ∑v:EdgeWord N n,(W v:ℂ)*(traceFeature s v:ℂ)*(traceFeature t v:ℂ):=by
    exact_mod_cast sewn_pair_is_feature_gram W I s t
  let g(s t:TraceType n)(v:EdgeWord N n):ℂ:=
    star (a s)*b t*((W v:ℂ)*(traceFeature s v:ℂ)*(traceFeature t v:ℂ))
  calc
    _=∑s:TraceType n,∑t:TraceType n,∑v:EdgeWord N n,g s t v:=by
      unfold finitePairing
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      rw [show (n.factorial:ℂ)*(star (a s)*b t*(sewnPair W s t:ℂ))=
        star (a s)*b t*((n.factorial:ℂ)*(sewnPair W s t:ℂ)) by ring,H,mul_sum]
    _=∑s:TraceType n,∑v:EdgeWord N n,∑t:TraceType n,g s t v:=by
      apply sum_congr rfl
      intro s _
      exact sum_comm
    _=∑v:EdgeWord N n,∑s:TraceType n,∑t:TraceType n,g s t v:=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro v _
      unfold coefficientVector
      simp only [star_sum,star_mul',Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro s _
      unfold g
      rw [show star (traceFeature s v:ℂ)=(traceFeature s v:ℂ) from Complex.conj_ofReal _]
      ring

theorem exact_diagonal (W:EdgeWord N n→ℝ) (I:∀v (p:TraceType n),W (v ∘ p)=W v)
    (a:TraceType n→ℂ):
    (n.factorial:ℂ)*finitePairing W a a=
      ((∑v:EdgeWord N n,W v*Complex.normSq (coefficientVector a v):ℝ):ℂ):=by
  rw [actual_feature_factor W I a a,Complex.ofReal_sum]
  apply sum_congr rfl
  intro v _
  rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
  ring

theorem finite_positive_radical (W:EdgeWord N n→ℝ) (I:∀v (p:TraceType n),W (v ∘ p)=W v)
    (P:∀v,0<W v) (a:TraceType n→ℂ):
    0≤(finitePairing W a a).re∧
      (finitePairing W a a=0↔∀v:EdgeWord N n,coefficientVector a v=0):=by
  have H:=exact_diagonal W I a
  have fac:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  have U:∀v:EdgeWord N n,0≤W v*Complex.normSq (coefficientVector a v):=
    fun v=>mul_nonneg (P v).le (Complex.normSq_nonneg _)
  have S:0≤∑v:EdgeWord N n,W v*Complex.normSq (coefficientVector a v):=
    sum_nonneg (fun v _=>U v)
  constructor
  · have E:=congrArg Complex.re H
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re] at E
    exact nonneg_of_mul_nonneg_right (E ▸ S) fac
  · have facN:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    constructor
    · intro Z
      rw [Z,mul_zero] at H
      have E:∑v:EdgeWord N n,W v*Complex.normSq (coefficientVector a v)=0:=
        Complex.ofReal_eq_zero.mp H.symm
      have R:=(Finset.sum_eq_zero_iff_of_nonneg (fun v _=>U v)).mp E
      intro v
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (R v (mem_univ v))).resolve_left (P v).ne')
    · intro Z
      simp only [Z,Complex.normSq_zero,mul_zero,Finset.sum_const_zero,Complex.ofReal_zero] at H
      exact (mul_eq_zero.mp H).resolve_left facN

end AdS4CFT3.M2AllRankTraceGram
