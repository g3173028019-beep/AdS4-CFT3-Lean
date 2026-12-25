import AdS4CFT3.OscillatoryPermutation
/-! # Exact finite-rank reduction of the original localized ABJM matrix integral
At every rank n and positive level k the symmetric Abel limit of the original
complex two-matrix model is exactly the normalized, positive reduced model.
This starts from the finite-dimensional localization formula, not full 3d QFT.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Filter AdS4CFT3.QuantumGas
open scoped Topology
def gasTerm {n : ℕ} (k : ℕ) (ρ : Perm n) (x : Vec n) : ℂ :=
  (∏ i, (boltz (x i):ℂ)) * ∏ i, (boltz ((x (ρ i)-x i)/(k:ℝ)):ℂ)

theorem raw_rescale {n k : ℕ} (hk : 0<k) (ρ : Perm n) :
    rawTerm (csLevel k) ρ = ((2*(Real.pi:ℂ))⁻¹)^n * ∫ x : Vec n,gasTerm k ρ x := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h (q : Vec n) : dualSingle q*(∏i,(boltz (relFreq (csLevel k) ρ q i):ℂ)) =
      gasTerm k ρ ((2*Real.pi) • q) := by
    unfold dualSingle fourierWeight gasTerm
    apply congrArg₂ (·*·) rfl
    apply Finset.prod_congr rfl;intro i _
    congr 2
    simp only [Pi.smul_apply,smul_eq_mul,relFreq,csLevel]
    field_simp;ring
  unfold rawTerm
  simp_rw [h]
  rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=by positivity),Module.finrank_pi,
    Fintype.card_fin,Complex.real_smul]
  push_cast
  rw [inv_pow]

theorem gasTerm_integrable {n : ℕ} (k : ℕ) (ρ : Perm n) : Integrable (gasTerm k ρ) := by
  have hI : Integrable (fun x : Vec n => ∏i,(boltz (x i):ℂ)) :=
    Integrable.fintype_prod (f:=fun (_:Fin n) t => (boltz t:ℂ))
      fun _ => Complex.ofRealCLM.integrable_comp boltz_integrable
  apply hI.norm.mono'
  · have h : Continuous (gasTerm k ρ) := by unfold gasTerm boltz;fun_prop (disch := intros;positivity)
    exact h.aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro x
    rw [gasTerm,norm_mul,norm_prod]
    have hb : (∏ i,‖(boltz ((x (ρ i)-x i)/(k:ℝ)):ℂ)‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => boltz_bound _)
    simpa only [norm_prod,mul_one] using
      mul_le_mul_of_nonneg_left hb (norm_nonneg (∏ i,(boltz (x i):ℂ)))

private theorem kernel_entry {k : ℕ} (x y : ℝ) : kernel k x y =
    Real.sqrt (weight k x)*Real.sqrt (weight k y) * (2*boltz ((x-y)/(k:ℝ))) := by
  unfold kernel boltz
  rw [div_div,show (k:ℝ)*2=2*(k:ℝ) by ring]
  simp only [mul_inv_rev,div_eq_mul_inv];ring
private theorem det_single {n k : ℕ} (hk : 0<k) (ρ : Perm n) (x : Vec n) :
    gasTerm k ρ x = (2*(Real.pi:ℂ)*k)^n*∏ i,(kernel k (x (ρ i)) (x i):ℂ) := by
  have hprod := Equiv.prod_comp ρ (fun i => Real.sqrt (weight k (x i)))
  have hs : (∏i,Real.sqrt (weight k (x i)))^2 = ∏i, weight k (x i) := by
    simp only [←Finset.prod_pow];apply Finset.prod_congr rfl
    exact fun i _ => Real.sq_sqrt (weight_pos hk _).le
  have h : (∏i, kernel k (x (ρ i)) (x i)) =
      (∏i,boltz (x i))/(4*Real.pi*k)^n *
        (2^n*∏i,boltz ((x (ρ i)-x i)/(k:ℝ))) := by
    simp_rw [kernel_entry,Finset.prod_mul_distrib]
    rw [hprod,←sq,hs]
    simp only [weight,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hid : (∏i,boltz (x i))*(∏i,boltz ((x (ρ i)-x i)/(k:ℝ))) =
      (2*Real.pi*k)^n*(∏i,kernel k (x (ρ i)) (x i)) := by
    rw [h,show 4*Real.pi*k=(2*Real.pi*k)*2 by ring,mul_pow (2*Real.pi*k) 2]
    let b : ℝ := 2*Real.pi*k
    let f := ∏i,boltz (x i)
    let g := ∏i,boltz ((x (ρ i)-x i)/(k:ℝ))
    have hb : b ≠ 0 := by dsimp [b];positivity
    change f*g=b^n*(f/(b^n*(2:ℝ)^n)*((2:ℝ)^n*g))
    field_simp
  simpa only [gasTerm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.ofReal_prod] using congrArg Complex.ofReal hid

theorem gasTerm_sum {k n : ℕ} (hk : 0<k) (x : Vec n) :
    (∑ρ : Perm n,sgn ρ*gasTerm k ρ x) =
      (2*(Real.pi:ℂ)*k)^n*(minor k x:ℂ) := by
  simp_rw [det_single hk,mul_left_comm (sgn _) ((2*(Real.pi:ℂ)*k)^n),←Finset.mul_sum]
  apply congrArg (fun z : ℂ => (2*(Real.pi:ℂ)*k)^n*z)
  have h := congrArg Complex.ofReal (Matrix.det_apply' (Matrix.of fun i j => kernel k (x i) (x j)))
  simpa [minor,sgn] using h.symm
theorem raw_sum_eq_minor {k n : ℕ} (hk : 0<k) :
    (∑ρ : Perm n,sgn ρ*rawTerm (csLevel k) ρ) =
      ((2*(Real.pi:ℂ))⁻¹)^n*(2*(Real.pi:ℂ)*k)^n*((∫ x : Vec n,minor k x:ℝ):ℂ) := by
  simp_rw [raw_rescale hk,mul_left_comm (sgn _) (((2*(Real.pi:ℂ))⁻¹)^n),←Finset.mul_sum]
  rw [mul_assoc]
  apply congrArg (fun z : ℂ => ((2*(Real.pi:ℂ))⁻¹)^n*z)
  calc (∑ρ : Perm n,sgn ρ*∫x : Vec n,gasTerm k ρ x) =
        ∫ x : Vec n,∑ρ : Perm n,sgn ρ*gasTerm k ρ x := by
         rw [integral_finsetSum _ (fun ρ _ => (gasTerm_integrable k ρ).const_mul (sgn ρ))]
         simp_rw [integral_const_mul]
       _ = _ := by simp_rw [gasTerm_sum hk,integral_const_mul,integral_complex_ofReal]

private theorem pref_cancel {k n : ℕ} (hk : 0<k) :
    originalPref n*(n.factorial:ℂ)*((Real.pi/csLevel k:ℝ):ℂ)^n*
      (((2*(Real.pi:ℂ))⁻¹)^n*(2*(Real.pi:ℂ)*k)^n) = (n.factorial:ℂ)⁻¹ := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let b := 2*(Real.pi:ℂ)
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) hp
  let c := ((Real.pi/csLevel k:ℝ):ℂ)
  have hbase : c*b⁻¹*(b*k)=b^2 := by
    dsimp [b,c,csLevel];push_cast;field_simp;ring
  change ((n.factorial:ℂ)^2*b^(2*n))⁻¹*n.factorial*c^n*(b⁻¹^n*(b*k)^n)=_
  rw [pow_mul]
  have hpow := congrArg (fun t:ℂ => t^n) hbase
  simp only [mul_pow] at hpow
  calc _ = ((n.factorial:ℂ)^2*(b^2)^n)⁻¹*n.factorial*(c^n*b⁻¹^n*(b*(k:ℂ))^n) := by ring
       _ = _ := by rw [mul_pow b (k:ℂ),hpow];field_simp

/-- Exact equality in the Gaussian (Abel) prescription for the original
oscillatory localized matrix integral at every rank, including rank zero. -/
theorem original_to_reduced {k : ℕ} (hk : 0<k) (n : ℕ) :
    Tendsto (original k n) (𝓝[>] 0) (𝓝 (reducedPartition k n:ℂ)) := by
  have h := original_tendsto_raw hk n
  rw [raw_sum_eq_minor hk,←mul_assoc,←mul_assoc] at h
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hr : (reducedPartition k n:ℂ) =
      (n.factorial:ℂ)⁻¹*((∫ x : Vec n,minor k x:ℝ):ℂ) := by
    rw [←fredholm_eq_reduced hk,fredholmCoefficient];push_cast;ring
  rw [hr,←pref_cancel hk (n:=n)]
  convert h using 2 <;> ring
theorem original_rank_one {k : ℕ} (hk : 0<k) :
    Tendsto (original k 1) (𝓝[>] 0) (𝓝 ((1/(4*(k:ℝ)):ℝ):ℂ)) := by
  simpa only [←fredholm_eq_reduced hk,fredholm_one hk] using original_to_reduced hk 1
#print axioms original_to_reduced
#print axioms original_rank_one
end AdS4CFT3.Oscillatory
