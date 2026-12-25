import AdS4CFT3.OscillatoryABJM

/-! # One-mass ABJM determinant terms at arbitrary finite rank

Shifting the second hyperbolic determinant by d multiplies its auxiliary
Fourier integral by a single character of the total auxiliary coordinate.
We preserve this unit-modulus factor through absolute Fubini, Gaussian
integration, and symmetric regulator removal. Nothing is inferred by
differentiating an ill-defined oscillatory integral. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def move {n : ℕ} (d : ℝ) (z : DVec n) : DVec n := (fun i => z.1 i+d,z.2)
def total {n : ℕ} (x : Vec n) := ∑ i, x i
def twist {n : ℕ} (d : ℝ) (x : Vec n) := char d (total x)
def masked {n : ℕ} (d : ℝ) (w : DVec n) := dualW w*twist d w.2
def reg {n : ℕ} (d a ε : ℝ) (σ τ : Perm n) :=
  ∫ z : DVec n, posW a ε z*(links σ z*links τ (move d z))
def reducedTerm {n : ℕ} (d a : ℝ) (ρ : Perm n) :=
  ∫ q : Vec n, twist d q*(dualSingle q*∏i,(boltz (relFreq a ρ q i):ℂ))

lemma total_cont {n : ℕ} : Continuous (@total n) := by unfold total; fun_prop
lemma twist_cont {n : ℕ} (d : ℝ) : Continuous (@twist n d) := by unfold twist char; have h:=@total_cont n;fun_prop
@[simp] lemma twist_norm {n : ℕ} (d : ℝ) (q : Vec n) : ‖twist d q‖=1 := char_norm _ _
lemma masked_cont {n : ℕ} (d : ℝ) : Continuous (@masked n d) :=
  dualW_cont.mul ((twist_cont d).comp continuous_snd)
lemma masked_int {n : ℕ} (d : ℝ) : Integrable (@masked n d) := by
  apply dualW_integrable.norm.mono' (masked_cont d).aestronglyMeasurable
  exact .of_forall fun x => by simp [masked]
lemma twist_prod {n : ℕ} (d : ℝ) (q : Vec n) : twist d q=∏ i, char d (q i) := by
  unfold twist total char; rw [←Complex.exp_sum]; congr 1
  simp [Finset.mul_sum,Finset.sum_mul]

def singlePhase {n : ℕ} (σ : Perm n) (z : DVec n) (q : Vec n) := ∏ i,char (link σ z i) (q i)

lemma twist_phase {n : ℕ} (d : ℝ) (τ : Perm n) (z : DVec n) (q : Vec n) :
    twist d q *singlePhase τ z q=singlePhase τ (move d z) q := by
  rw [twist_prod]; unfold singlePhase; rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [char_add]; congr 1; unfold link move; dsimp; ring

lemma link_inverse {n : ℕ} (σ : Perm n) (z : DVec n) :
    (∫ p : Vec n,dualSingle p*singlePhase σ z p)=links σ z := by
  simp only [dualSingle,singlePhase,←Finset.prod_mul_distrib]
  let f (i : Fin n) (x : ℝ) := (fourierWeight x:ℂ)*char (link σ z i) x
  change (∫ p : Vec n, ∏i,f i (p i))=_
  rw [integral_fintype_prod_volume_eq_prod]; simp [f,links,sech_inverse]

lemma shifted_inverse {n : ℕ} (d : ℝ) (σ τ : Perm n) (z : DVec n) :
    (∫ w : DVec n, masked d w*phase σ τ z w)=links σ z*links τ (move d z) := by
  have hh (w : DVec n) : masked d w*phase σ τ z w =
    (dualSingle w.1*singlePhase σ z w.1)*(dualSingle w.2*singlePhase τ (move d z) w.2) := by
    rw [←twist_phase]
    change ((dualSingle w.1*dualSingle w.2)*twist d w.2)*(singlePhase σ z w.1*singlePhase τ z w.2)=_
    ring
  simp_rw [hh]
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_mul (μ:=volume) (ν:=volume)
    (fun p=>dualSingle p*singlePhase σ z p) (fun q=>dualSingle q*singlePhase τ (move d z) q),link_inverse,link_inverse]

lemma shifted_fourier {n : ℕ} (d a : ℝ) {ε : ℝ} (he : 0<ε) (σ τ : Perm n) :
    reg d a ε σ τ = ∫ w : DVec n, masked d w*∏i,paired a ε (plusFreq w i) (minusFreq σ τ w i) := by
  let F (z w : DVec n) := posW a ε z*(masked d w*phase σ τ z w)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm := (posW_integrable (n:=n) a he).norm.mul_prod (masked_int (n:=n) d).norm
    apply hm.mono'
    · have hc : Continuous (Function.uncurry F) := by
        unfold Function.uncurry F
        exact ((posW_cont a ε).comp continuous_fst).mul (((masked_cont d).comp continuous_snd).mul (phase_cont σ τ))
      exact hc.aestronglyMeasurable
    · exact .of_forall fun v => by simp [Function.uncurry,F,phase_norm]
  calc
    reg d a ε σ τ = ∫ z : DVec n, ∫ w : DVec n, F z w := by
        unfold reg F; simp_rw [integral_const_mul,shifted_inverse]
    _ = _ := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae; apply Filter.Eventually.of_forall; intro w
      unfold F
      simp_rw [mul_left_comm (posW a ε _) (masked d w),integral_const_mul,pos_transform he]

lemma at_zero_integral {n : ℕ} (d a : ℝ) (ρ : Perm n) :
    (∫ w : DVec n, masked d w*∏i,char (relFreq a ρ w.2 i) (w.1 i)) = reducedTerm d a ρ := by
  let F (w : DVec n) := masked d w*∏i,char (relFreq a ρ w.2 i) (w.1 i)
  have hF : Integrable F := by
    apply (masked_int d).norm.mono'
    · have hc : Continuous F := by unfold F char relFreq;have h:=@masked_cont n d;fun_prop
      exact hc.aestronglyMeasurable
    · exact .of_forall fun w => by simp [F,norm_prod,char_norm]
  change (∫ w : DVec n,F w)=_
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_symm F hF]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro q
  let f (i : Fin n) (p : ℝ) := (fourierWeight p:ℂ)*char (relFreq a ρ q i) p
  have h (p : Vec n) : F (p,q) = (twist d q*dualSingle q)*∏i,f i (p i) := by
    unfold F masked dualW dualSingle f; simp only [Finset.prod_mul_distrib]; ring
  simp_rw [h,integral_const_mul,integral_fintype_prod_volume_eq_prod]
  simp [f,sech_inverse,mul_assoc]

theorem shifted_term_limit {n : ℕ} (d : ℝ) {a : ℝ} (ha : 0<a) (σ τ : Perm n) :
    Tendsto (fun ε => reg d a ε σ τ) (𝓝[>] 0) (𝓝 (((π/a:ℝ):ℂ)^n*reducedTerm d a (rel σ τ))) := by
  let F (ε : ℝ) (w : DVec n) := masked d w*∏ i,paired a ε (plusFreq w i) (minusFreq σ τ w i)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  have ht : Tendsto (fun ε => ∫ w : DVec n,F ε w) (𝓝[>] 0) (𝓝 (∫ w, F 0 w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w : DVec n=> ‖masked d w‖*(π/a)^n)
    · apply Filter.Eventually.of_forall; intro ε
      have hc : Continuous (F ε) := by unfold F plusFreq minusFreq paired damp;have h:=@masked_cont n d;fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [hp] with ε he
      apply Filter.Eventually.of_forall; intro w
      dsimp only [F]; rw [norm_mul,norm_prod]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc _ ≤ ∏ _i : Fin n, π/a := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => paired_bound ha he.le _ _)
           _ = _ := by simp [div_pow]
    · exact (masked_int (n:=n) d).norm.mul_const _
    · apply Filter.Eventually.of_forall; intro w
      have hc (i : Fin n) := continuous_paired ha (plusFreq w i) (minusFreq σ τ w i)
      suffices h : Continuous (fun ε=>F ε w) from h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      unfold F; fun_prop
  have hl : Tendsto (fun ε=>reg d a ε σ τ) (𝓝[>] 0) (𝓝 (∫ w,F 0 w)) := by
    apply ht.congr'; filter_upwards [hp] with ε he;exact (shifted_fourier d a he σ τ).symm
  simp only [F,phase_cancel ha,mul_left_comm (masked d _) (((π/a:ℝ):ℂ)^n),integral_const_mul,at_zero_integral] at hl
  exact hl

end AdS4CFT3.MassGas
