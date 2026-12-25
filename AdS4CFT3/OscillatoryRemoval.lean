import AdS4CFT3.OscillatoryFubini
/-! # Removal of the Gaussian regulator in every determinant term, at every rank
After Gaussian integration the only nonseparable dependence is a bilinear
phase involving the relative permutation. Each remaining p integral is the
absolutely convergent sech Fourier inverse.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Filter AdS4CFT3.QuantumGas
open scoped Topology ComplexConjugate
def rel {n : ℕ} (σ τ : Perm n) : Perm n := σ.trans τ.symm
def relFreq {n : ℕ} (a : ℝ) (ρ : Perm n) (q : Vec n) (i : Fin n) : ℝ :=
  (q (ρ i)-q i)/(2*a)
def rawTerm {n : ℕ} (a : ℝ) (ρ : Perm n) : ℂ :=
  ∫ q : Vec n, dualSingle q * ∏ i, (boltz (relFreq a ρ q i):ℂ)

theorem regulator_removal {n : ℕ} {a : ℝ} (ha : 0<a) (σ τ : Perm n) :
    Tendsto (fun ε : ℝ => regTerm a ε σ τ) (𝓝[>] 0)
      (𝓝 (∫ w : DVec n, dualW w*∏i,paired a 0 (plusFreq w i) (minusFreq σ τ w i))) := by
  let F (ε : ℝ) (w : DVec n) := dualW w*∏ i,paired a ε (plusFreq w i) (minusFreq σ τ w i)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  have hl : Tendsto (fun ε => ∫ w : DVec n, F ε w) (𝓝[>] 0) (𝓝 (∫ w, F 0 w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w : DVec n => ‖dualW w‖*(Real.pi/a)^n)
    · apply Filter.Eventually.of_forall;intro ε
      have hc : Continuous (F ε) := by unfold F plusFreq minusFreq paired damp;fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [hp] with ε he
      apply Filter.Eventually.of_forall;intro w
      dsimp only [F]
      rw [norm_mul,norm_prod]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc _ ≤ ∏ _i : Fin n, Real.pi/a := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
               (fun _ _ => paired_bound ha he.le _ _)
           _ = _ := by simp [div_pow]
    · exact (dualW_integrable (n:=n)).norm.mul_const _
    · apply Filter.Eventually.of_forall;intro w
      have hc (i : Fin n) := continuous_paired ha (plusFreq w i) (minusFreq σ τ w i)
      suffices h : Continuous (fun ε => F ε w) from h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      unfold F;fun_prop
  apply hl.congr'; filter_upwards [hp] with ε he
  exact (regTerm_fourier he σ τ).symm

private theorem char_prod_sum {n : ℕ} (x y : Vec n) :
    (∏ i, char (x i) (y i)) = char (∑ i, x i*y i) 1 := by
  unfold char; rw [←Complex.exp_sum];congr 1
  simp only [mul_one,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
private theorem sum_square {n : ℕ} (x y : Vec n) :
    ∑ i, (x i+y i)^2 = (∑i,(x i)^2)+(∑i,(y i)^2)+2*∑i,x i*y i := by
  simp_rw [show ∀ i, (x i+y i)^2 = (x i)^2+(y i)^2+2*(x i*y i) by intro i;ring,
    Finset.sum_add_distrib,←Finset.mul_sum]
theorem phase_cancel {n : ℕ} {a : ℝ} (ha : 0<a) (σ τ : Perm n) (w : DVec n) :
    (∏i,paired a 0 (plusFreq w i) (minusFreq σ τ w i)) =
      ((Real.pi/a:ℝ):ℂ)^n * ∏ i,char (relFreq a (rel σ τ) w.2 i) (w.1 i) := by
  simp_rw [paired_zero ha,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply congrArg (fun z : ℂ => ((Real.pi/a:ℝ):ℂ)^n*z)
  rw [char_prod_sum,char_prod_sum]
  apply congrArg (fun t => char t 1)
  simp only [mul_one,minusFreq,plusFreq,relFreq,sub_mul,div_mul_eq_mul_div,←Finset.sum_div,
    Finset.sum_sub_distrib,sum_square]
  have hσ := Equiv.sum_comp σ (fun i => (w.1 (σ.symm i))^2)
  have hτ := Equiv.sum_comp τ (fun i => (w.2 (τ.symm i))^2)
  have hστ := Equiv.sum_comp σ (fun i => w.1 (σ.symm i)*w.2 (τ.symm i))
  simp only [Equiv.symm_apply_apply] at hσ hτ hστ
  rw [←hσ,←hτ,←hστ]
  simp only [rel,Equiv.trans_apply]
  simp only [mul_comm (w.2 _) (w.1 _),Finset.sum_sub_distrib]
  ring

private theorem final_dual_integral {n : ℕ} (a : ℝ) (ρ : Perm n) :
    (∫ w : DVec n, dualW w * ∏i,char (relFreq a ρ w.2 i) (w.1 i)) = rawTerm a ρ := by
  let F (w : DVec n) := dualW w * ∏i,char (relFreq a ρ w.2 i) (w.1 i)
  have hF : Integrable F := by
    apply dualW_integrable.norm.mono'
    · have hc : Continuous F := by unfold F char relFreq;fun_prop
      exact hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by simp [F,norm_prod,char_norm]
  change (∫ w : DVec n, F w) = _
  rw [Measure.volume_eq_prod (Vec n) (Vec n), integral_prod_symm F hF]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro q
  let f (i : Fin n) (p : ℝ) := (fourierWeight p:ℂ)*char (relFreq a ρ q i) p
  have h (p : Vec n) : F (p,q) = dualSingle q * ∏i,f i (p i) := by
    unfold F dualW dualSingle f; simp only [Finset.prod_mul_distrib];ring
  simp_rw [h,integral_const_mul,integral_fintype_prod_volume_eq_prod]
  simp [f,sech_inverse]
/-- The limit of either determinant-permutation term of the original regulated
localized ABJM integral, with both permutations arbitrary. -/
theorem term_tendsto {n : ℕ} {a : ℝ} (ha : 0<a) (σ τ : Perm n) :
    Tendsto (fun ε : ℝ => regTerm a ε σ τ) (𝓝[>] 0)
      (𝓝 (((Real.pi/a:ℝ):ℂ)^n*rawTerm a (rel σ τ))) := by
  have h := regulator_removal ha σ τ
  simp_rw [phase_cancel ha,mul_left_comm (dualW _) (((Real.pi/a:ℝ):ℂ)^n),
    integral_const_mul,final_dual_integral] at h
  exact h
#print axioms term_tendsto
end AdS4CFT3.Oscillatory
