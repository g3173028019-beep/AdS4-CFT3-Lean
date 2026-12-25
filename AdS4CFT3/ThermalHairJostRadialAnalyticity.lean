import AdS4CFT3.ThermalHairJostUniformPicard

/-!
# Interior frequency analyticity of the normalized radial Jost field

Both radial integrals of each true Picard iterate are holomorphic on
one common open frequency window. The inner optical phase may diverge
or oscillate at the geometric endpoint; its pointwise cap follows by
comparison with the observation radius, and the quotient in the outer
integral has a uniform finite bound from the linear horizon zero.
Uniform Picard convergence then gives holomorphy of the actual field.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Real
open scoped Topology

variable {R b : ℝ} {S U τ : ℝ→ℝ} {Ω : Set ℂ} {a : ℂ}

lemma phase_parameter (τ : ℝ→ℝ) (x : ℝ) : Differentiable ℂ (fun z=>phase z τ x) := by
  unfold phase; fun_prop
lemma load_parameter (U : ℝ→ℝ) (x : ℝ) : Differentiable ℂ (fun z=>load z U x) := by
  unfold load; fun_prop

lemma phase_frequency_cap (z : ℂ) {Z : ℝ} (B : ‖z‖≤Z) (τ : ℝ→ℝ) (x : ℝ) :
    ‖phase z τ x‖≤Real.exp (2*Z*|τ x|) := by
  rw [phase_norm]; apply Real.exp_le_exp.mpr
  calc (2*z.re)*τ x ≤ |(2*z.re)*τ x|:=le_abs_self _
       _ = 2*|z.re| * |τ x|:=by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
       _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans B) (by norm_num)) (abs_nonneg _)

lemma Window.picard_uniform_cap (W : Window R b S U τ Ω) (a : ℂ) (n : ℕ) {z : ℂ} (hz : z∈Ω) {x : ℝ} (e : x∈Ioc R b) :
    ‖physicalIterate R b S U τ a n z x‖≤2*‖a‖*weight (damping W.M W.c) R b :=
  (W.iterate_cap a hz n x ⟨e.1.le,e.2⟩).trans (mul_le_mul_of_nonneg_left (weight_mono (W.patches z hz).damping_pos.le R e.2)
    (mul_nonneg (by norm_num) (norm_nonneg _)))

lemma Window.inner_parameter (W : Window R b S U τ Ω) (hΩ : IsOpen Ω) {Y : ℂ→ℝ→ℂ} {K : ℝ}
    (K0 : 0≤K) (C : ∀ z∈Ω,Continuous (Y z)) (D : ∀ x∈Ioc R b,DifferentiableOn ℂ (fun z=>Y z x) Ω)
    (H : ∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K) {y : ℝ} (e : y∈Ioc R b) :
    DifferentiableOn ℂ (fun z=>inner R b (phase z τ) (load z U) (Y z) y) Ω := by
  apply holomorphic_interval e.1.le hΩ (M:=Real.exp (2*W.size*|τ y|)*(W.M*K))
  · intro z hz; exact (W.patches z hz).driving_meas (C z hz).continuousOn
  · intro x v
    have i:x∈Ioc R b:=⟨v.1,v.2.trans e.2⟩
    simpa only [driving,trim,if_pos i] using
      ((phase_parameter τ x).differentiableOn.fun_mul ((load_parameter U x).differentiableOn.fun_mul (D x i)))
  · intro z hz x v; let A:=W.patches z hz; have i:x∈Ioc R b:=⟨v.1,v.2.trans e.2⟩
    simp only [driving,trim,if_pos i,norm_mul]
    exact mul_le_mul ((A.order i e v.2).trans (phase_frequency_cap z (W.freqBound z hz) τ y))
      (mul_le_mul (A.bounded x i) (H z hz x i) (norm_nonneg _) A.cap)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le

lemma Window.flux_parameter (W : Window R b S U τ Ω) (hΩ : IsOpen Ω) {Y : ℂ→ℝ→ℂ} {K : ℝ}
    (K0 : 0≤K) (C : ∀ z∈Ω,Continuous (Y z)) (D : ∀ x∈Ioc R b,DifferentiableOn ℂ (fun z=>Y z x) Ω)
    (H : ∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K) {y : ℝ} (e : y∈Ioc R b) :
    DifferentiableOn ℂ (fun z=>flux R b (phase z τ) (load z U) (principal S) (Y z) y) Ω := by
  simp only [flux,trim,if_pos e]
  exact (W.inner_parameter hΩ K0 C D H e).div ((phase_parameter τ y).differentiableOn.mul_const _)
    (fun z hz=>mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ((W.patches z hz).positive e).ne'))

theorem Window.picard_analytic (W : Window R b S U τ Ω) (hΩ : IsOpen Ω) (a : ℂ) (n : ℕ) :
    ∀ x∈Icc R b,DifferentiableOn ℂ (fun z=>physicalIterate R b S U τ a n z x) Ω := by
  induction n with
  | zero=>intro _ _; change DifferentiableOn ℂ (fun _ : ℂ=>(0:ℂ)) Ω; fun_prop
  | succ n ih=>
    intro x e
    let K:=2*‖a‖*weight (damping W.M W.c) R b
    have k0:0≤K:=mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos ..).le
    let Y:=physicalIterate R b S U τ a n
    have c:∀ z∈Ω,Continuous (Y z):=fun z hz=>W.iterate_cont a z hz n
    have h:∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K:=fun z hz x p=>W.picard_uniform_cap a n hz p
    have d:∀ y∈Ioc R b,DifferentiableOn ℂ (fun z=>Y z y) Ω:=fun y p=>ih y ⟨p.1.le,p.2⟩
    apply DifferentiableOn.const_add
    apply holomorphic_interval e.1 hΩ (M:=W.M*K/W.c)
    · exact fun z hz=>(W.patches z hz).flux_meas (c z hz).continuousOn k0 (h z hz)
    · exact fun y p=>W.flux_parameter hΩ k0 c d h ⟨p.1,p.2.trans e.2⟩
    · exact fun z hz y _=>(W.patches z hz).flux_bound k0 (h z hz) y

theorem Window.seed_analytic (W : Window R b S U τ Ω) (hΩ : IsOpen Ω) {f : ℂ→ℝ→ℂ}
    (H : ∀ z∈Ω,Solves R b (phase z τ) (load z U) (principal S) a (f z)) {x : ℝ} (e : x∈Icc R b) :
    DifferentiableOn ℂ (fun z=>f z x) Ω :=
  (W.uniform_at_radius H e).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n=>W.picard_analytic hΩ a n x e)) hΩ

#print axioms Window.seed_analytic
end AdS4CFT3.Scalar.Thermal.Jost
