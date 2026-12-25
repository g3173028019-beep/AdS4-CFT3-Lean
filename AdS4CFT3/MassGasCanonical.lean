import AdS4CFT3.MassGasTransform

/-! # Finite-rank one-mass localized partition function = positive-gas characteristic integral

The positive gas measure is the same as at zero mass. Only the phase
exp(−i m Σxᵢ/2) is new. The displayed equality is obtained from the
original two-matrix integral, not taken as a deformed Fermi-gas ansatz. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory Filter
open scoped Topology

/-- d=−πm in angular eigenvalue conventions. Common translation leaves
the two Vandermonde factors unchanged and shifts only the second chiral product. -/
def abel (k n : ℕ) (d ε : ℝ) :=
  originalPref n*∫ z : DVec n,posW (csLevel k) ε z*
   ((hyperRatio z.1 z.2:ℂ)*(hyperRatio (move d z).1 (move d z).2:ℂ))

lemma abel_zero (k n : ℕ) (ε : ℝ) : abel k n 0 ε=original k n ε := by
  simp only [abel,original,move,add_zero,pow_two]

lemma moved_ratio {n : ℕ} (d : ℝ) (z : DVec n) : hyperRatio (move d z).1 (move d z).2 =
  pairProd (fun i j => 2*sinh ((z.1 j-z.1 i)/2))*pairProd (fun i j => 2*sinh ((z.2 j-z.2 i)/2))*
    ∏ i,∏ j,boltz (z.1 i-z.2 j+d) := by
  simp only [move,hyperRatio,add_sub_add_right_eq_sub]
  simp_rw [show ∀ a b : ℝ,a+d-b=a-b+d by intros; ring]

lemma moved_int {n : ℕ} (d a : ℝ) {ε : ℝ} (he : 0<ε) (σ τ : Perm n) :
    Integrable (fun z : DVec n=>posW a ε z*(links σ z*links τ (move d z))) := by
  apply (posW_integrable a he).norm.mono'
  · have hc : Continuous (fun z : DVec n=>posW a ε z*(links σ z*links τ (move d z))) := by
      unfold links link move boltz; fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro z
    rw [norm_mul,norm_mul]
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg (links_bound σ z) (links_bound τ (move d z)) (norm_nonneg _) (by norm_num)) (norm_nonneg _)

lemma abel_sum {n k : ℕ} {ε : ℝ} (he : 0<ε) (d : ℝ) :
    abel k n d ε=originalPref n*∑σ : Perm n,∑τ : Perm n,(sgn σ*sgn τ)*reg d (csLevel k) ε σ τ := by
  let g (σ τ : Perm n) (z : DVec n) := (sgn σ*sgn τ)*(posW (csLevel k) ε z*(links σ z*links τ (move d z)))
  have hg (σ τ : Perm n) : Integrable (g σ τ) := (moved_int d (csLevel k) he σ τ).const_mul _
  have hh (z : DVec n) : posW (csLevel k) ε z*((hyperRatio z.1 z.2:ℂ)*(hyperRatio (move d z).1 (move d z).2:ℂ)) =
      ∑σ : Perm n, ∑τ : Perm n,g σ τ z := by
    rw [hyperRatio_sum z,hyperRatio_sum (move d z)]
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro τ _; unfold g;ring
  unfold abel; simp_rw [hh]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hg σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => hg _ τ)]
  simp [g,reg,integral_const_mul]

lemma abel_to_terms {k : ℕ} (hk : 0<k) (n : ℕ) (d : ℝ) :
    Tendsto (abel k n d) (𝓝[>] 0) (𝓝 (originalPref n*(n.factorial:ℂ)*((π/csLevel k:ℝ):ℂ)^n*
      ∑ρ : Perm n,sgn ρ*reducedTerm d (csLevel k) ρ)) := by
  let c := ((π/csLevel k:ℝ):ℂ)^n
  have ht (σ τ : Perm n) := (shifted_term_limit d (csLevel_pos hk) σ τ).const_mul (sgn σ*sgn τ)
  have hs := (tendsto_finsetSum Finset.univ (fun σ _=>tendsto_finsetSum Finset.univ (fun τ _=>ht σ τ))).const_mul (originalPref n)
  change Tendsto _ _ (𝓝 (originalPref n*∑σ : Perm n,∑τ : Perm n,(sgn σ*sgn τ)*(c*reducedTerm d (csLevel k) (rel σ τ)))) at hs
  simp_rw [mul_left_comm (sgn _*sgn _) c,←Finset.mul_sum] at hs
  rw [relative_sum] at hs
  apply Filter.Tendsto.congr' (f₁:=fun ε:ℝ=>originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*reg d (csLevel k) ε σ τ)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
    exact (abel_sum he d).symm
  · convert hs using 2 <;> dsimp [c] <;> ring

lemma twist_rescale {n : ℕ} (d : ℝ) (x : Vec n) :
    twist (d/(2*π)) ((2*π) • x)=twist d x := by
  unfold twist total char
  congr 2
  simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  field_simp [Real.pi_pos.ne']

lemma term_rescale {k n : ℕ} (hk:0<k) (d:ℝ) (ρ:Perm n) :
    reducedTerm d (csLevel k) ρ=((2*(π:ℂ))⁻¹)^n*
        ∫ x : Vec n,twist (d/(2*π)) x*gasTerm k ρ x := by
  have h (q : Vec n) : dualSingle q*(∏i,(boltz (relFreq (csLevel k) ρ q i):ℂ)) =
      gasTerm k ρ ((2*π) • q) := by
    unfold dualSingle fourierWeight gasTerm
    apply congrArg₂ (·*·) rfl
    apply Finset.prod_congr rfl;intro i _
    congr 2
    simp only [Pi.smul_apply,smul_eq_mul,relFreq,csLevel]; field_simp; ring
  let F (x : Vec n) := twist (d/(2*π)) x*gasTerm k ρ x
  have e (q : Vec n) : twist d q*(dualSingle q*∏i,(boltz (relFreq (csLevel k) ρ q i):ℂ)) = F ((2*π) • q) := by
    rw [h]; unfold F; rw [twist_rescale]
  unfold reducedTerm; simp_rw [e]
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR:=by positivity),Module.finrank_pi,Fintype.card_fin,Complex.real_smul]
  push_cast; rw [inv_pow]

lemma twistGas_int {k n : ℕ} (d : ℝ) (ρ : Perm n) : Integrable (fun x : Vec n=>twist d x*gasTerm k ρ x) := by
  apply (gasTerm_integrable k ρ).norm.mono'
  · have hc : Continuous (fun x : Vec n=>twist d x*gasTerm k ρ x) := by
      have ht:=@twist_cont n d;unfold gasTerm boltz;fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · exact .of_forall fun x=>by simp

lemma terms_minor {k n : ℕ} (hk:0<k) (d:ℝ) :
    (∑ρ : Perm n,sgn ρ*reducedTerm d (csLevel k) ρ) =
      ((2*(π:ℂ))⁻¹)^n*(2*(π:ℂ)*k)^n*(∫ x : Vec n,twist (d/(2*π)) x*(minor k x:ℂ)) := by
  simp_rw [term_rescale hk,mul_left_comm (sgn _) (((2*(π:ℂ))⁻¹)^n),←Finset.mul_sum]
  rw [mul_assoc]
  apply congrArg (fun z : ℂ=>((2*(π:ℂ))⁻¹)^n*z)
  calc
    _ = ∫ x : Vec n,∑ρ : Perm n,sgn ρ*(twist (d/(2*π)) x*gasTerm k ρ x) := by
      rw [integral_finsetSum _ (fun ρ _=>(twistGas_int (d/(2*π)) ρ).const_mul (sgn ρ))];simp_rw [integral_const_mul]
    _ = _ := by
      simp_rw [mul_left_comm (sgn _) (twist (d/(2*π)) _),←Finset.mul_sum,gasTerm_sum hk,
        mul_left_comm (twist (d/(2*π)) _) ((2*(π:ℂ)*k)^n),integral_const_mul]

lemma norm_cancel {k n : ℕ} (hk : 0<k) :
    originalPref n*(n.factorial:ℂ)*((π/csLevel k:ℝ):ℂ)^n*
      (((2*(π:ℂ))⁻¹)^n*(2*(π:ℂ)*k)^n)=(n.factorial:ℂ)⁻¹ := by
  let b:ℂ:=2*(π:ℂ)
  let c:ℂ:=((π/csLevel k:ℝ):ℂ)
  have hb : b≠0 := by dsimp [b]; exact mul_ne_zero (by norm_num) (by exact_mod_cast pi_pos.ne')
  have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hkC : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hπ : (π:ℂ)≠0 := by exact_mod_cast pi_pos.ne'
  have hc : c*b⁻¹*(b*k)=b^2 := by dsimp [c,b,csLevel];push_cast; field_simp;ring
  change ((n.factorial:ℂ)^2*b^(2*n))⁻¹*n.factorial*c^n*(b⁻¹^n*(b*k)^n)=_
  rw [pow_mul]
  calc
    _ = ((n.factorial:ℂ)^2*(b^2)^n)⁻¹*n.factorial*((c*b⁻¹)*(b*k))^n := by rw [mul_pow (c*b⁻¹) (b*k),mul_pow c b⁻¹];ring
    _ = _ := by rw [hc];field_simp

/-- Characteristic integral before normalization by Z(0); m is the
standard real mass, not the shifted eigenvalue d. -/
def partition (k n : ℕ) (m : ℝ) :=
  (n.factorial:ℂ)⁻¹*(∫ x : Vec n,twist (-m/2) x*(minor k x:ℂ))

theorem original_characteristic {k : ℕ} (hk:0<k) (n : ℕ) (m : ℝ) :
    Tendsto (abel k n (-π*m)) (𝓝[>] 0) (𝓝 (partition k n m)) := by
  have h:=abel_to_terms hk n (-π*m)
  rw [terms_minor hk,←mul_assoc,norm_cancel hk,show -π*m/(2*π)= -m/2 by field_simp] at h
  exact h

end AdS4CFT3.MassGas
