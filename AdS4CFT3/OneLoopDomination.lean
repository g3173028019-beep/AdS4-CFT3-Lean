import AdS4CFT3.OneLoopLocalization
/-! # Removing the full one-loop mode cutoff at fixed positive Abel regulator
The bound uses monotonicity of the integer product, not pointwise convergence
alone. A residual Gaussian on both eigenvalue sets dominates uniformly in M.
-/
noncomputable section
namespace AdS4CFT3.OneLoop
open Filter MeasureTheory AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory
open scoped Topology
def squareSum {n : ℕ} (z : DVec n) := ∑ i, ((z.1 i)^2+(z.2 i)^2)
theorem squareSum_nonneg {n : ℕ} (z : DVec n) : 0≤squareSum z :=
  Finset.sum_nonneg fun _ _ => by positivity
theorem fst_sq_le {n : ℕ} (z : DVec n) (i : Fin n) : (z.1 i)^2≤squareSum z :=
  (le_add_of_nonneg_right (sq_nonneg (z.2 i))).trans
    (Finset.single_le_sum (f:=fun j => (z.1 j)^2+(z.2 j)^2) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem snd_sq_le {n : ℕ} (z : DVec n) (i : Fin n) : (z.2 i)^2≤squareSum z :=
  (le_add_of_nonneg_left (sq_nonneg (z.1 i))).trans
    (Finset.single_le_sum (f:=fun j => (z.1 j)^2+(z.2 j)^2) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem posW_abs {n : ℕ} (a ε : ℝ) (z : DVec n) :
    ‖posW a ε z‖ = Real.exp (-ε*squareSum z) := by
  rw [posW_exp,Complex.norm_exp]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,squareSum]
private theorem intProd_mono (u : ℝ) : Monotone (intProd u) := by
  apply monotone_nat_of_le_succ;intro m
  change intProd u m ≤ ∏ i ∈ Finset.range (m+1),intMode u i
  rw [Finset.prod_range_succ]
  exact le_mul_of_one_le_right (intProd_pos u m).le (by unfold intMode;exact le_add_of_nonneg_right (by positivity))
private theorem root_bound (t : ℝ) (M : ℕ) :
    |rootEigen t M| ≤ 2*Real.exp (|t|/2) := by
  have hm : Monotone (fun m => |rootEigen t m|) := by
    intro m m' hmm
    simp only [rootEigen,vectorWeylReg,vector_relative_eq,abs_mul,
      abs_of_pos (intProd_pos _ _)]
    exact mul_le_mul_of_nonneg_left (intProd_mono _ hmm) (by positivity)
  have h := hm.ge_of_tendsto (root_eigen_limit t).abs M
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Real.abs_sinh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  apply h.trans
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (|t|/2),Real.exp_pos (-(|t|/2))]
private theorem chiral_bound (t : ℝ) (M : ℕ) : |chiralEigen t M| ≤ 1 := by
  let u := t/(2*Real.pi)
  have hm (j : ℕ) : halfMode u (j+1) ≤ halfMode u j := by
    unfold halfMode
    push_cast
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith [show 0 ≤ (j:ℝ) by positivity]
  have hp (j : ℕ) : 0≤(halfMode u (j+1)/halfMode u j)^(j+1) :=
    pow_nonneg (div_nonneg (halfMode_pos _ _).le (halfMode_pos _ _).le) _
  have hrel : 0≤relativeChiral u M :=
    Finset.prod_nonneg fun j _ => hp j
  have hle : relativeChiral u M ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hp j) (fun j _ => pow_le_one₀
      (div_nonneg (halfMode_pos _ _).le (halfMode_pos _ _).le)
      ((div_le_one (halfMode_pos _ _)).mpr (hm j)))
  change |chiralZero*(chiralCut u M/chiralCut 0 M)| ≤ 1
  rw [chiralZero_eq,chiral_relative_eq,abs_of_nonneg (by positivity)]
  linarith
private theorem root_bound_sq {n : ℕ} (z : DVec n) (δ : ℝ) (hd : 0<δ)
    {a b : ℝ} (ha : a^2≤squareSum z) (hb : b^2≤squareSum z) (M : ℕ) :
    |rootEigen (a-b) M|≤2*Real.exp (δ*squareSum z+1/(4*δ)) := by
  apply (root_bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h (t : ℝ) (ht : t^2≤squareSum z) : |t| ≤ δ*squareSum z+1/(4*δ) := by
    have he : |t| ≤ δ*t^2+1/(4*δ) := by
      calc |t| ≤ (δ*t^2*(4*δ)+1)/(4*δ) := by
              apply (le_div_iff₀ (by positivity : 0<4*δ)).2
              have hs := sq_nonneg (2*δ*|t|-1)
              ring_nf at hs;rw [sq_abs] at hs;nlinarith
           _ = _ := by field_simp
    exact he.trans (by gcongr)
  linarith [abs_sub a b,h a ha,h b hb]
private theorem pair_bound {n : ℕ} (f : Fin n→Fin n→ℝ) {B : ℝ} (hB : 1≤B)
    (h : ∀i j,|f i j|≤B) : |pairProd f| ≤ B^(n*n) := by
  unfold pairProd
  simp only [Finset.prod_filter,Finset.abs_prod]
  calc _ ≤ ∏ _i : Fin n,∏ _j : Fin n,B := by
         apply Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
         intro i _
         apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
         intro j _
         split_ifs
         · exact h i j
         · simpa using hB
       _ = _ := by simp [pow_mul]
theorem density_bound {n : ℕ} (z : DVec n) (M : ℕ) {δ : ℝ} (hd : 0<δ) :
    |abjmModeDensity z M| ≤ (2*Real.exp (δ*squareSum z+1/(4*δ)))^(4*(n*n)) := by
  let B := 2*Real.exp (δ*squareSum z+1/(4*δ))
  have hB : 1≤B := by
    have hp : (0:ℝ)≤δ*squareSum z+1/(4*δ) := by have := squareSum_nonneg z;positivity
    have := Real.one_le_exp_iff.mpr hp
    unfold B;linarith
  have h1 := pair_bound (fun i j => rootEigen (z.1 j-z.1 i) M) hB
    (fun i j => root_bound_sq z δ hd (fst_sq_le z j) (fst_sq_le z i) M)
  have h2 := pair_bound (fun i j => rootEigen (z.2 j-z.2 i) M) hB
    (fun i j => root_bound_sq z δ hd (snd_sq_le z j) (snd_sq_le z i) M)
  have h3 : |∏i,∏j,chiralEigen (z.1 i-z.2 j) M| ≤ 1 := by
    simp only [Finset.abs_prod];apply Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
    intro i _;exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => chiral_bound _ _)
  unfold abjmModeDensity
  rw [abs_pow,abs_mul,abs_mul,show 4*(n*n)=(n*n+n*n)*2 by omega,pow_mul,pow_add]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg h1 h2 (by positivity) (by positivity))
    h3 (by positivity) (by positivity)).trans_eq (mul_one _)

def cutoffPartition (k n M : ℕ) (ε : ℝ) : ℂ :=
  originalPref n*∫ z : DVec n, posW (csLevel k) ε z*(abjmModeDensity z M:ℂ)

theorem cutoffPartition_limit (k n : ℕ) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun M : ℕ => cutoffPartition k n M ε) atTop (𝓝 (original k n ε)) := by
  let r : ℕ := 4*(n*n)
  let δ := ε/(2*((r:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ];positivity
  have hcr : (r:ℝ)*δ ≤ ε/2 := by
    dsimp [δ];rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  let c := (2:ℝ)^r*Real.exp ((r:ℝ)/(4*δ))
  have hbd (M : ℕ) (z : DVec n) :
      ‖posW (csLevel k) ε z*(abjmModeDensity z M:ℂ)‖ ≤ c*‖posW 0 (ε/2) z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,posW_abs,posW_abs]
    apply (mul_le_mul_of_nonneg_left (density_bound z M hd) (Real.exp_pos _).le).trans
    change _*(2*Real.exp (δ*squareSum z+1/(4*δ)))^r ≤ _
    rw [mul_pow,←Real.exp_natCast_mul]
    unfold c
    rw [show Real.exp (-ε*squareSum z)*(2^r*Real.exp ((r:ℝ)*(δ*squareSum z+1/(4*δ)))) =
        (2:ℝ)^r*(Real.exp (-ε*squareSum z)*Real.exp ((r:ℝ)*(δ*squareSum z+1/(4*δ)))) by ring,
      mul_assoc,←Real.exp_add,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have hz := mul_le_mul_of_nonneg_right hcr (squareSum_nonneg z)
    linarith only [show (r:ℝ)*(δ*squareSum z+1/(4*δ))=(r:ℝ)*δ*squareSum z+(r:ℝ)/(4*δ) by ring,hz]
  unfold cutoffPartition original
  apply Filter.Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun M (z : DVec n) => posW (csLevel k) ε z*(abjmModeDensity z M:ℂ))
    (f:=fun z : DVec n => posW (csLevel k) ε z*(hyperRatio z.1 z.2:ℂ)^2)
    (fun z : DVec n => c*‖posW 0 (ε/2) z‖)
  · apply Filter.Eventually.of_forall;intro M
    have h : Continuous (fun z : DVec n => posW (csLevel k) ε z*(abjmModeDensity z M:ℂ)) := by
      unfold abjmModeDensity pairProd chiralEigen rootEigen vectorWeylReg chiralReg
      simp_rw [vector_relative_eq,chiral_relative_eq]
      unfold intProd intMode relativeChiral halfMode
      fun_prop (disch := intros;positivity)
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun M => Filter.Eventually.of_forall (hbd M)
  · exact (posW_integrable 0 (half_pos he)).norm.const_mul _
  · apply Filter.Eventually.of_forall;intro z
    have hr : Tendsto (fun M : ℕ => (abjmModeDensity z M:ℂ)) atTop
        (𝓝 (((hyperRatio z.1 z.2)^2:ℝ):ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (abjm_density_limit z)
    simpa only [Complex.ofReal_pow] using hr.const_mul (posW (csLevel k) ε z)
#print axioms cutoffPartition_limit
end AdS4CFT3.OneLoop
