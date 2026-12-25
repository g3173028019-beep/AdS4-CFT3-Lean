import AdS4CFT3.HyperbolicCauchy
import AdS4CFT3.OscillatoryRemoval
/-! # Reassembling the regulated localized ABJM partition function
The normalization is the eigenvalue measure `1/((n!)² (2π)^(2n))`.
The symmetrically Gaussian-regulated double integral, not its divergent
unregulated Lebesgue counterpart, is used throughout.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Filter AdS4CFT3.QuantumGas
open scoped Topology ComplexConjugate
def sgn {n : ℕ} (σ : Perm n) : ℂ := ((σ.sign:ℤ):ℂ)
def csLevel (k : ℕ) : ℝ := k/(4*Real.pi)
def originalPref (n : ℕ) : ℂ := ((n.factorial:ℂ)^2*(2*(Real.pi:ℂ))^(2*n))⁻¹
/-- The localized U(n)_k × U(n)_{−k} ABJM matrix integral with a common
Abel factor exp(−ε Σ_i(μ_i²+ν_i²)). No path integral is postulated. -/
def original (k n : ℕ) (ε : ℝ) : ℂ :=
  originalPref n*∫ z : DVec n, posW (csLevel k) ε z * (hyperRatio z.1 z.2:ℂ)^2
theorem csLevel_pos {k : ℕ} (hk : 0<k) : 0<csLevel k := by unfold csLevel;positivity

theorem posW_exp {n : ℕ} (a ε : ℝ) (z : DVec n) :
    posW a ε z = Complex.exp (((-ε*(∑i, ((z.1 i)^2+(z.2 i)^2)):ℝ):ℂ) +
        (((a*(∑i, ((z.1 i)^2-(z.2 i)^2)):ℝ):ℂ)*Complex.I)) := by
  unfold posW posSingle wave
  rw [←Complex.exp_sum,←Complex.exp_sum,←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp only [den,map_sum,map_mul,map_neg,map_pow,Complex.conj_ofReal,map_sub,
    Complex.conj_I,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_sub,mul_neg,sub_neg_eq_add]
  simp_rw [neg_mul,sub_mul,add_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem hyperRatio_sum {n : ℕ} (z : DVec n) :
    (hyperRatio z.1 z.2:ℂ) = ∑ σ : Perm n, sgn σ*links σ z := by
  have h := Matrix.det_apply' (hyperMatrix z.1 z.2).transpose
  rw [Matrix.det_transpose,hyperbolic_cauchy] at h
  simpa [hyperMatrix,Matrix.transpose_apply,sgn,links,link] using congrArg Complex.ofReal h

theorem boltz_bound (x : ℝ) : ‖(boltz x:ℂ)‖ ≤ 1 := by
  have h := Real.one_le_cosh (x/2)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold boltz;positivity),boltz]
  exact inv_le_one_of_one_le₀ (by linarith)
theorem links_bound {n : ℕ} (σ : Perm n) (z : DVec n) : ‖links σ z‖ ≤ 1 := by
  rw [links,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => boltz_bound _)
theorem reg_integrable {n : ℕ} (a : ℝ) {ε : ℝ} (he : 0<ε) (σ τ : Perm n) :
    Integrable (fun z : DVec n => posW a ε z*(links σ z*links τ z)) := by
  apply (posW_integrable a he).norm.mono'
  · have h : Continuous (fun z : DVec n => posW a ε z*(links σ z*links τ z)) := by
      unfold links link boltz;fun_prop (disch := intros;positivity)
    exact h.aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro z
    rw [norm_mul,norm_mul]
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg (links_bound σ z) (links_bound τ z) (norm_nonneg _) (by norm_num)) (norm_nonneg _)

theorem original_sum {k n : ℕ} {ε : ℝ} (he : 0<ε) :
    original k n ε = originalPref n * ∑σ : Perm n, ∑τ : Perm n,
        (sgn σ*sgn τ)*regTerm (csLevel k) ε σ τ := by
  let g (σ τ : Perm n) (z : DVec n) := (sgn σ*sgn τ)*(posW (csLevel k) ε z*(links σ z*links τ z))
  have hg (σ τ : Perm n) : Integrable (g σ τ) := (reg_integrable (csLevel k) he σ τ).const_mul _
  have hh (z : DVec n) : posW (csLevel k) ε z*(hyperRatio z.1 z.2:ℂ)^2 =
      ∑σ : Perm n,∑τ : Perm n,g σ τ z := by
    rw [hyperRatio_sum,pow_two]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro σ _; apply Finset.sum_congr rfl;intro τ _;unfold g;ring
  unfold original
  simp_rw [hh]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hg σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => hg _ τ)]
  simp [g,regTerm,integral_const_mul]

theorem relative_sum {n : ℕ} (g : Perm n → ℂ) :
    (∑σ : Perm n,∑τ : Perm n,(sgn σ*sgn τ)*g (rel σ τ)) =
      (n.factorial:ℂ)*∑ρ : Perm n,sgn ρ*g ρ := by
  have hi (σ τ : Perm n) : sgn σ*sgn τ = sgn (rel σ τ) := by
    simp [sgn,rel,Equiv.Perm.sign_trans,Equiv.Perm.sign_symm,mul_comm]
  simp_rw [hi]
  rw [Finset.sum_comm]
  have h (τ : Perm n) : (∑ σ : Perm n, sgn (rel σ τ)*g (rel σ τ)) =
      ∑ρ : Perm n,sgn ρ*g ρ := Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (fun ρ => sgn ρ*g ρ)
  simp_rw [h]
  simp [Fintype.card_perm,nsmul_eq_mul]
theorem original_tendsto_raw {k : ℕ} (hk : 0<k) (n : ℕ) :
    Tendsto (original k n) (𝓝[>] 0)
      (𝓝 (originalPref n*(n.factorial:ℂ)*((Real.pi/csLevel k:ℝ):ℂ)^n*
         ∑ρ : Perm n,sgn ρ*rawTerm (csLevel k) ρ)) := by
  let c := ((Real.pi/csLevel k:ℝ):ℂ)^n
  have ht (σ τ : Perm n) := (term_tendsto (csLevel_pos hk) σ τ).const_mul (sgn σ*sgn τ)
  have hs := (tendsto_finsetSum Finset.univ (fun σ _ =>
    tendsto_finsetSum Finset.univ (fun τ _ => ht σ τ))).const_mul (originalPref n)
  change Tendsto _ _ (𝓝 (originalPref n * ∑ σ : Perm n, ∑ τ : Perm n,
       (sgn σ*sgn τ)*(c*rawTerm (csLevel k) (rel σ τ)))) at hs
  simp_rw [mul_left_comm (sgn _*sgn _) c,←Finset.mul_sum] at hs
  rw [relative_sum] at hs
  apply Filter.Tendsto.congr' (f₁:=fun ε : ℝ => originalPref n *
     ∑σ : Perm n, ∑τ : Perm n,(sgn σ*sgn τ)*regTerm (csLevel k) ε σ τ)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε hε
    exact (original_sum hε).symm
  · convert hs using 2 <;> dsimp [c] <;> ring
#print axioms original_tendsto_raw
end AdS4CFT3.Oscillatory
