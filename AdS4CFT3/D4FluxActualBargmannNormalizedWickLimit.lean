import AdS4CFT3.D4FluxActualBargmannTraceWickLimit
import AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion

/-! # Actually unit-normalized equal-length Gaussian multitrace Wick limit

Each literal single trace is normalized by its genuine
finite-N Gaussian norm. The product of normalized traces has
the exact rank-power normalization inherited from the actual
color count. The previously proven actual Gram rank limit
therefore equals the number of matching label permutations,
including repeated labels. When no compatible permutation
exists the limit is exactly zero. This is a true factorization
statement in the explicit diagonal Gaussian protected model,
not an assertion of the physical strongly coupled ABJM OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannNormalizedWickLimit
open scoped Topology ComplexConjugate
open Filter
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualUniversalTraceCollisionRelations (Letter traceMap)
open D4FluxActualTraceCollisionNormalForm (word)
open D4FluxActualBargmannTraceWordContractions (rowFact rowFact_pos actual_trace_product)
open D4FluxActualBargmannNormalizedTraceFusion (normalizedTrace normalization amplitude_factor normalization_conj actual_normalized_word)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualNormalizedBargmannOrbitProducts (gram_scaled)
open D4FluxActualBargmannDistinctPacketGram (matchingCount)
open D4FluxActualBargmannInjectiveContractions (matchingPerms)
open D4FluxActualBargmannTraceWickLimit (rate actual_Wick_limit)
variable {k m n:ℕ}
def wordAmplitude (v:Fin m→Letter k):ℝ:=∏j:Fin m,Real.sqrt (rowFact (v j).val:ℝ)
theorem wordAmplitude_pos (v:Fin m→Letter k):0<wordAmplitude v:=
  Finset.prod_pos (fun j _=>Real.sqrt_pos_of_pos (by exact_mod_cast rowFact_pos (v j).val))
theorem wordAmplitude_sq (v:Fin m→Letter k):
    wordAmplitude v^2=∏j:Fin m,(rowFact (v j).val:ℝ):=by
  unfold wordAmplitude
  rw [←Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _=>Real.sq_sqrt (Nat.cast_nonneg _))
theorem rank_scale (N:ℕ) (v:Fin m→Letter k):
    (∏j:Fin m,normalization N (v j))=
      ((((Real.sqrt (N:ℝ))^m*wordAmplitude v)⁻¹:ℝ):ℂ):=by
  unfold normalization
  simp_rw [amplitude_factor]
  push_cast
  rw [Finset.prod_inv_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [wordAmplitude]
def normalizedWord (N:ℕ) (v:Fin m→Letter k):Polys N:=∏j:Fin m,normalizedTrace N (v j)
theorem normalized_word_gram (N:ℕ) (v:Fin m→Letter k) (w:Fin n→Letter k):
    gram (normalizedWord N v) (normalizedWord N w)=
      ((((Real.sqrt (N:ℝ))^m*wordAmplitude v)⁻¹:ℝ):ℂ)*
      ((((Real.sqrt (N:ℝ))^n*wordAmplitude w)⁻¹:ℝ):ℂ)*
      gram (traceMap N k (word v)) (traceMap N k (word w)):=by
  rw [normalizedWord,normalizedWord,actual_normalized_word,actual_normalized_word,gram_scaled,
    map_prod]
  simp_rw [normalization_conj,rank_scale]
theorem equal_length_rate {N:ℕ} (hN:0<N) (v w:Fin m→Letter k):
    gram (normalizedWord N v) (normalizedWord N w)=
      rate m v w N/((wordAmplitude v*wordAmplitude w:ℝ):ℂ):=by
  rw [normalized_word_gram,rate,actual_trace_product,actual_trace_product]
  have P:(Real.sqrt (N:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos_of_pos (by exact_mod_cast hN:0<(N:ℝ))).ne'
  have A:(wordAmplitude v:ℂ)≠0:=by exact_mod_cast (wordAmplitude_pos v).ne'
  have B:(wordAmplitude w:ℂ)≠0:=by exact_mod_cast (wordAmplitude_pos w).ne'
  have Q:(Real.sqrt (N:ℝ):ℂ)^2=(N:ℂ):=by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N:0≤(N:ℝ))
  have R:(Real.sqrt (N:ℝ):ℂ)^m*(Real.sqrt (N:ℝ):ℂ)^m=(N:ℂ)^m:=by
    rw [←mul_pow,←pow_two,Q]
  push_cast
  rw [←mul_inv,show (Real.sqrt (N:ℝ):ℂ)^m*(wordAmplitude v:ℂ)*
    ((Real.sqrt (N:ℝ):ℂ)^m*(wordAmplitude w:ℂ))=
    (N:ℂ)^m*((wordAmplitude v:ℂ)*(wordAmplitude w:ℂ)) by rw [←R];ring]
  field_simp [A,B,show (N:ℂ)≠0 by exact_mod_cast (Nat.ne_of_gt hN)]
theorem actual_equal_limit (v w:Fin m→Letter k):
    Tendsto (fun N:ℕ=>gram (normalizedWord N v) (normalizedWord N w)) atTop
      (𝓝 (((matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)))/
        ((wordAmplitude v*wordAmplitude w:ℝ):ℂ))):=by
  have A:((wordAmplitude v*wordAmplitude w:ℝ):ℂ)≠0:=by
    exact_mod_cast (mul_pos (wordAmplitude_pos v) (wordAmplitude_pos w)).ne'
  have E: Tendsto (fun N:ℕ=>rate m v w N/((wordAmplitude v*wordAmplitude w:ℝ):ℂ)) atTop
    (𝓝 (((matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)))/
      ((wordAmplitude v*wordAmplitude w:ℝ):ℂ))):=(actual_Wick_limit v w).div_const _
  apply E.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N H
  exact (equal_length_rate (by omega) v w).symm
theorem amplitude_preserved (v w:Fin m→Letter k) (π:matchingPerms v w):
    wordAmplitude v=wordAmplitude w:=by
  unfold wordAmplitude
  simp_rw [π.property]
  exact (Equiv.prod_comp π.val (fun j=>Real.sqrt (rowFact (v j).val:ℝ))).symm
theorem exact_Wick_factor (v w:Fin m→Letter k):
    ((matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)))/
      ((wordAmplitude v*wordAmplitude w:ℝ):ℂ)=(matchingCount v w:ℂ):=by
  by_cases H:matchingCount v w=0
  · simp [H]
  · obtain ⟨π⟩:Nonempty (matchingPerms v w):=(Nat.card_ne_zero.mp H).1
    have E:=amplitude_preserved v w π
    rw [←E,←pow_two,wordAmplitude_sq]
    have P:((∏j:Fin m,(rowFact (v j).val:ℝ)):ℂ)≠0:=by
      exact_mod_cast (Finset.prod_pos (fun j (_:j∈Finset.univ)=>show 0<(rowFact (v j).val:ℝ) from by exact_mod_cast rowFact_pos (v j).val)).ne'
    push_cast at P ⊢
    exact mul_div_cancel_right₀ _ P
theorem normalized_Wick_limit (v w:Fin m→Letter k):
    Tendsto (fun N:ℕ=>gram (normalizedWord N v) (normalizedWord N w)) atTop
      (𝓝 (matchingCount v w:ℂ)):=by
  have E:=actual_equal_limit v w
  rwa [exact_Wick_factor] at E
end AdS4CFT3.D4FluxActualBargmannNormalizedWickLimit
#print axioms AdS4CFT3.D4FluxActualBargmannNormalizedWickLimit.normalized_Wick_limit
