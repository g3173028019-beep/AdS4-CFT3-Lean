import AdS4CFT3.D4FluxActualBargmannNormalizedWickLimit

/-! # Actual normalized Gaussian multitrace orthogonality for unequal lengths

For m and n normalized single-trace factors the true
Gaussian Gram has the exact rank polynomial bound min(m,n),
while normalization contributes N^{−(m+n)/2}.
The remaining positive inverse-square-root rank power
therefore forces every unequal-length overlap to zero,
including repeated or colliding rows at finite rank.
Combined with the equal-length exact permutation limit,
this is genuine planar Fock factorization in the stipulated
diagonal Gaussian model, not the full interacting CFT. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannNormalizedUnequalLimit
open Filter
open scoped Topology
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualBargmannTraceWordContractions (actual_trace_product)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannNormalizedWickLimit (normalizedWord normalized_word_gram wordAmplitude wordAmplitude_pos)
open D4FluxActualBargmannTraceWickLimit (rate actual_rate)
open D4FluxActualBargmannAllRankTraceGram (traceGramPoly)
variable {k m n:ℕ}
theorem rank_power_identity {N:ℕ} (m n:ℕ):
    (Real.sqrt (N:ℝ):ℂ)^m*(Real.sqrt (N:ℝ):ℂ)^n=
      (N:ℂ)^(min m n)*(Real.sqrt (N:ℝ):ℂ)^(max m n-min m n):=by
  have H:m+n=2*min m n+(max m n-min m n):=by omega
  rw [←pow_add,H,pow_add,pow_mul,show (Real.sqrt (N:ℝ):ℂ)^2=(N:ℂ) by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N:0≤(N:ℝ))]
theorem exact_normalized_rate {N:ℕ} (hN:0<N) (v:Fin m→Letter k) (w:Fin n→Letter k):
    gram (normalizedWord N v) (normalizedWord N w)=
      (rate (min m n) v w N/((wordAmplitude v*wordAmplitude w:ℝ):ℂ))*
        ((Real.sqrt (N:ℝ):ℂ)⁻¹)^(max m n-min m n):=by
  rw [normalized_word_gram,rate,actual_trace_product,actual_trace_product]
  have P:(Real.sqrt (N:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos_of_pos (by exact_mod_cast hN:0<(N:ℝ))).ne'
  have A:(wordAmplitude v:ℂ)≠0:=by exact_mod_cast (wordAmplitude_pos v).ne'
  have B:(wordAmplitude w:ℂ)≠0:=by exact_mod_cast (wordAmplitude_pos w).ne'
  have Q:=rank_power_identity (N:=N) m n
  push_cast
  rw [←mul_inv,show (Real.sqrt (N:ℝ):ℂ)^m*(wordAmplitude v:ℂ)*
    ((Real.sqrt (N:ℝ):ℂ)^n*(wordAmplitude w:ℂ))=
    ((N:ℂ)^(min m n)*(Real.sqrt (N:ℝ):ℂ)^(max m n-min m n))*
      ((wordAmplitude v:ℂ)*(wordAmplitude w:ℂ)) by rw [←Q];ring]
  rw [inv_pow]
  field_simp [A,B,P,show (N:ℂ)≠0 by exact_mod_cast (Nat.ne_of_gt hN)]
theorem inverse_sqrt_rank :Tendsto (fun N:ℕ=>(Real.sqrt (N:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
  have E:Tendsto (fun N:ℕ=>Real.sqrt ((N:ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)):=
    Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_inv_atTop_nhds_zero_nat
  rw [Real.sqrt_zero] at E
  have F: Tendsto (fun N:ℕ=>(Real.sqrt ((N:ℝ)⁻¹):ℂ)) atTop (𝓝 ((0:ℝ):ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp E
  simpa only [Real.sqrt_inv,Complex.ofReal_inv,Complex.ofReal_zero] using F
theorem normalized_unequal_limit (v:Fin m→Letter k) (w:Fin n→Letter k) (h:m≠n):
    Tendsto (fun N:ℕ=>gram (normalizedWord N v) (normalizedWord N w)) atTop (𝓝 0):=by
  have E:=actual_rate (min m n) v w le_rfl
  have T:=E.div_const ((wordAmplitude v*wordAmplitude w:ℝ):ℂ)
  have S:=inverse_sqrt_rank.pow (max m n-min m n)
  have H:0<max m n-min m n:=by omega
  rw [zero_pow H.ne'] at S
  have F:=T.mul S
  rw [mul_zero] at F
  apply F.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact (exact_normalized_rate (by omega) v w).symm
end AdS4CFT3.D4FluxActualBargmannNormalizedUnequalLimit
#print axioms AdS4CFT3.D4FluxActualBargmannNormalizedUnequalLimit.normalized_unequal_limit
