import AdS4CFT3.M2AllRankProtectedProductCoefficients
import Mathlib.LinearAlgebra.Isomorphisms
/-!
# Nondegenerate measured finite-rank highest-weight quotient

The concrete symmetric color features constitute a finite
linear realization of the quotient by the genuine measured
radical. Their strictly positive localized form fixes the
product uniquely from all actual extremal three-point data.
Only the established k=1, zero-FI, opposite-null protected
sector is claimed here; no all-operator ABJM identity is used.
-/
noncomputable section
open scoped Classical
open Finset Complex
namespace AdS4CFT3.M2AllRankTraceGram
variable {N m n:ℕ}

def traceFeatureMap (N n:ℕ):TraceCoefficients n→ₗ[ℂ](EdgeWord N n→ℂ) where
  toFun a:=coefficientVector a
  map_add' a b:=by
    funext v
    simp [coefficientVector,add_mul,sum_add_distrib]
  map_smul' z a:=by
    funext v
    simp [coefficientVector,mul_assoc,mul_sum]

abbrev RealizedProtected (N n:ℕ):Type:=LinearMap.range (traceFeatureMap N n)

theorem exact_measured_radical (a:TraceCoefficients n) (N:ℕ):
    a∈LinearMap.ker (traceFeatureMap N n)↔traceRadical N a:=by
  rw [LinearMap.mem_ker,traceRadical,(actual_finite_trace_radical a N).2]
  constructor
  · intro E v
    exact congrFun E v
  · intro E
    exact funext E

abbrev actualProtectedQuotient (N n:ℕ):Type:=TraceCoefficients n ⧸ LinearMap.ker (traceFeatureMap N n)

def actualQuotientEquiv (N n:ℕ):
    actualProtectedQuotient N n≃ₗ[ℂ]RealizedProtected N n:=
  (traceFeatureMap N n).quotKerEquivRange

def represented (N:ℕ) (a:TraceCoefficients n):RealizedProtected N n:=
  ⟨coefficientVector a,⟨a,rfl⟩⟩

lemma every_realized_represented (A:RealizedProtected N n):
    ∃a:TraceCoefficients n,represented N a=A:=by
  obtain ⟨a,E⟩:=A.property
  exact ⟨a,Subtype.ext E⟩

def featureConvolution (f:EdgeWord N m→ℂ) (g:EdgeWord N n→ℂ)
    (w:EdgeWord N (m+n)):ℂ:=
  (∑p:TraceType (m+n),f (firstWord (w ∘ p))*g (secondWord (w ∘ p)))/
    ((m.factorial:ℂ)*(n.factorial:ℂ))

lemma feature_convolution_representation (a:TraceCoefficients m) (b:TraceCoefficients n):
    featureConvolution (coefficientVector (N:=N) a) (coefficientVector b)=
      coefficientVector (blockProduct a b):=by
  funext w
  unfold featureConvolution
  have M:(m.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  have D:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  apply (div_eq_iff (mul_ne_zero M D)).mpr
  rw [mul_comm]
  exact (block_product_feature a b w).symm

def realizedProduct (A:RealizedProtected N m) (B:RealizedProtected N n):RealizedProtected N (m+n):=
  ⟨featureConvolution A.val B.val,by
    obtain ⟨a,E⟩:=every_realized_represented A
    obtain ⟨b,F⟩:=every_realized_represented B
    refine ⟨blockProduct a b,?_⟩
    rw [←E,←F]
    exact (feature_convolution_representation (N:=N) a b).symm⟩

theorem realized_product_represented (a:TraceCoefficients m) (b:TraceCoefficients n) (N:ℕ):
    realizedProduct (represented N a) (represented N b)=represented N (blockProduct a b):=
  Subtype.ext (feature_convolution_representation a b)

def measuredFeaturePair (A B:RealizedProtected N n):ℂ:=
  (∑v:EdgeWord N n,(averagedEdgeWeight v:ℂ)*star (A.val v)*B.val v)/(n.factorial:ℂ)

theorem measured_feature_pair_literal (a b:TraceCoefficients n) (N:ℕ):
    measuredFeaturePair (represented N a) (represented N b)=actualProtectedGram a b N:=by
  unfold measuredFeaturePair
  have D:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  apply (div_eq_iff D).mpr
  rw [mul_comm]
  exact (actual_finite_trace_gram a b N).symm

theorem measured_feature_positive (A:RealizedProtected N n):
    0≤(measuredFeaturePair A A).re ∧
      (measuredFeaturePair A A=0↔A=0):=by
  obtain ⟨a,E⟩:=every_realized_represented A
  rw [←E,measured_feature_pair_literal]
  obtain ⟨G,R⟩:=actual_finite_trace_radical a N
  refine ⟨G,?_⟩
  rw [R]
  constructor
  · intro H
    exact Subtype.ext (funext H)
  · intro H v
    exact congrFun (congrArg Subtype.val H) v

lemma measured_feature_pair_sub_left (A B C:RealizedProtected N n):
    measuredFeaturePair (A-B) C=measuredFeaturePair A C-measuredFeaturePair B C:=by
  unfold measuredFeaturePair
  have E:(∑v:EdgeWord N n,(averagedEdgeWeight v:ℂ)*star ((A-B).val v)*C.val v)=
      ∑v:EdgeWord N n,((averagedEdgeWeight v:ℂ)*star (A.val v)*C.val v-
        (averagedEdgeWeight v:ℂ)*star (B.val v)*C.val v):=by
    apply sum_congr rfl
    intro v _
    change (averagedEdgeWeight v:ℂ)*star (A.val v-B.val v)*C.val v=_
    rw [star_sub]
    ring
  rw [E,sum_sub_distrib,sub_div]

theorem measured_feature_pair_separates (A B:RealizedProtected N n)
    (H:∀C:RealizedProtected N n,measuredFeaturePair A C=measuredFeaturePair B C):A=B:=by
  have E:measuredFeaturePair (A-B) (A-B)=0:=by
    rw [measured_feature_pair_sub_left,H,sub_self]
  exact sub_eq_zero.mp ((measured_feature_positive (A-B)).2.mp E)

theorem realized_product_physical_OPE (a:TraceCoefficients m) (b:TraceCoefficients n)
    (c:TraceCoefficients (m+n)) (N:ℕ) (φ:Fin 3→ℝ):
    measuredFeaturePair (realizedProduct (represented N a) (represented N b)) (represented N c)=
      actualProtectedTripleLinear a b c N φ:=by
  rw [realized_product_represented,measured_feature_pair_literal,actual_protected_three_point_product]

theorem actual_OPE_unique (a:TraceCoefficients m) (b:TraceCoefficients n)
    (P:RealizedProtected N (m+n)) (φ:Fin 3→ℝ)
    (H:∀c:TraceCoefficients (m+n),measuredFeaturePair P (represented N c)=
      actualProtectedTripleLinear a b c N φ):
    P=realizedProduct (represented N a) (represented N b):=by
  apply measured_feature_pair_separates
  intro C
  obtain ⟨c,E⟩:=every_realized_represented C
  rw [←E,H,realized_product_physical_OPE]

end AdS4CFT3.M2AllRankTraceGram
