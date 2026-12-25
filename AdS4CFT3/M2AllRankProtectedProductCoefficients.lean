import AdS4CFT3.M2AllRankProtectedBlockSymmetry
/-!
# The actual highest-weight product and its finite-rank null ideal

The product of two trace-neutral coefficient packets is the
pushforward under the actual block trace permutation. The full
symmetrical color-edge feature convolution proves its descent
through the exact localized Gram radical. The genuine
three-point data are exactly the old physical Gram evaluated
on this product, not just a comparison of Hilbert dimensions.
-/
noncomputable section
open scoped Classical
open Finset Complex
namespace AdS4CFT3.M2AllRankTraceGram
variable {N m n:ℕ}

abbrev TraceCoefficients (n:ℕ):Type:=TraceType n→ℂ

def blockProduct (a:TraceCoefficients m) (b:TraceCoefficients n):TraceCoefficients (m+n):=
  fun r=>∑s:TraceType m,∑t:TraceType n,if blockTrace s t=r then a s*b t else 0

lemma block_product_readout (a:TraceCoefficients m) (b:TraceCoefficients n)
    (F:TraceType (m+n)→ℂ):
    ∑r:TraceType (m+n),blockProduct a b r*F r=
      ∑s:TraceType m,∑t:TraceType n,a s*b t*F (blockTrace s t):=by
  unfold blockProduct
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [ite_mul,zero_mul]
  rw [sum_eq_single (blockTrace s t)]
  · simp
  · intro r _ R
    simp [Ne.symm R]
  · simp

lemma block_product_star (a:TraceCoefficients m) (b:TraceCoefficients n) (r:TraceType (m+n)):
    star (blockProduct a b r)=blockProduct (fun s=>star (a s)) (fun t=>star (b t)) r:=by
  unfold blockProduct
  simp only [star_sum,star_ite,star_zero,star_mul',mul_comm]

theorem block_product_feature (a:TraceCoefficients m) (b:TraceCoefficients n)
    (w:EdgeWord N (m+n)):
    (m.factorial:ℂ)*(n.factorial:ℂ)*coefficientVector (blockProduct a b) w=
      ∑p:TraceType (m+n),coefficientVector a (firstWord (w ∘ p))*
        coefficientVector b (secondWord (w ∘ p)):=by
  unfold coefficientVector at *
  rw [block_product_readout,mul_sum]
  have F(s:TraceType m)(t:TraceType n):
      (m.factorial:ℂ)*(n.factorial:ℂ)*(a s*b t*(traceFeature (blockTrace s t) w:ℂ))=
      a s*b t*∑p:TraceType (m+n),
        (traceFeature s (firstWord (w ∘ p)):ℂ)*(traceFeature t (secondWord (w ∘ p)):ℂ):=by
    have E:(m.factorial:ℂ)*(n.factorial:ℂ)*(traceFeature (blockTrace s t) w:ℂ)=
        ∑p:TraceType (m+n),(traceFeature s (firstWord (w ∘ p)):ℂ)*(traceFeature t (secondWord (w ∘ p)):ℂ):=
      by exact_mod_cast block_trace_feature s t w
    rw [←E]
    ring
  simp_rw [mul_sum,F,mul_sum]
  rw [sum_comm]
  -- Reorder the remaining t and permutation sums, then factor the two feature sums.
  have E:(∑t:TraceType n,∑s:TraceType m,∑p:TraceType (m+n),
      a s*b t*((traceFeature s (firstWord (w ∘ p)):ℂ)*(traceFeature t (secondWord (w ∘ p)):ℂ)))=
      ∑p:TraceType (m+n),∑t:TraceType n,∑s:TraceType m,
        a s*b t*((traceFeature s (firstWord (w ∘ p)):ℂ)*(traceFeature t (secondWord (w ∘ p)):ℂ)):=by
    calc
      _=∑t:TraceType n,∑p:TraceType (m+n),∑s:TraceType m,
        a s*b t*((traceFeature s (firstWord (w ∘ p)):ℂ)*(traceFeature t (secondWord (w ∘ p)):ℂ)):=by
        apply sum_congr rfl
        intro t _
        exact sum_comm
      _=_:=sum_comm
  rw [E]
  apply sum_congr rfl
  intro p _
  simp only [sum_mul]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  ring

def traceRadical (N:ℕ) (a:TraceCoefficients n):Prop:=actualProtectedGram a a N=0

theorem product_preserves_radical (a:TraceCoefficients m) (b:TraceCoefficients n)
    (H:traceRadical N a∨traceRadical N b):
    traceRadical N (blockProduct a b):=by
  apply (actual_finite_trace_radical (blockProduct a b) N).2.mpr
  intro w
  have E:(m.factorial:ℂ)*(n.factorial:ℂ)*coefficientVector (blockProduct a b) w=0:=by
    rw [block_product_feature]
    rcases H with A|B
    · have Z:∀v:EdgeWord N m,coefficientVector a v=0:=(actual_finite_trace_radical a N).2.mp A
      simp only [Z,zero_mul,sum_const_zero]
    · have Z:∀v:EdgeWord N n,coefficientVector b v=0:=(actual_finite_trace_radical b N).2.mp B
      simp only [Z,mul_zero,sum_const_zero]
  have M:(m.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  have D:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  exact (mul_eq_zero.mp E).resolve_left (mul_ne_zero M D)

def actualProtectedTripleLinear (a:TraceCoefficients m) (b:TraceCoefficients n)
    (c:TraceCoefficients (m+n)) (N:ℕ) (φ:Fin 3→ℝ):ℂ:=
  ∑s:TraceType m,∑t:TraceType n,∑r:TraceType (m+n),
    star (a s)*star (b t)*c r*actualProtectedTriple (N:=N) s t r φ

theorem actual_protected_three_point_product (a:TraceCoefficients m) (b:TraceCoefficients n)
    (c:TraceCoefficients (m+n)) (N:ℕ) (φ:Fin 3→ℝ):
    actualProtectedTripleLinear a b c N φ=actualProtectedGram (blockProduct a b) c N:=by
  unfold actualProtectedTripleLinear actualProtectedGram
  simp_rw [actual_extremal_three_point,block_product_star]
  let g(s:TraceType m)(t:TraceType n)(r:TraceType (m+n)):ℂ:=
    star (a s)*star (b t)*(c r*actualProtectedPair (N:=N) (blockTrace s t) r)
  symm
  calc
    _=∑r:TraceType (m+n),∑x:TraceType (m+n),
      blockProduct (fun s=>star (a s)) (fun t=>star (b t)) x*c r*actualProtectedPair (N:=N) x r:=sum_comm
    _=∑r:TraceType (m+n),∑s:TraceType m,∑t:TraceType n,g s t r:=by
      apply sum_congr rfl
      intro r _
      simpa only [g,mul_assoc] using block_product_readout (fun s=>star (a s)) (fun t=>star (b t))
        (fun x=>c r*actualProtectedPair (N:=N) x r)
    _=∑s:TraceType m,∑r:TraceType (m+n),∑t:TraceType n,g s t r:=sum_comm
    _=∑s:TraceType m,∑t:TraceType n,∑r:TraceType (m+n),g s t r:=by
      apply sum_congr rfl
      intro s _
      exact sum_comm
    _=_:=by simp only [g,mul_assoc]

end AdS4CFT3.M2AllRankTraceGram
