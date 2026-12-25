import AdS4CFT3.ThermalHairJostAnalyticSeed

/-!
# The incoming prescription is continuous up to real Fourier frequency

At the edge Re z=0 the modulus of the optical phase no longer decays
at the horizon. Pointwise convergence at every strictly exterior radius
and a common integrable cap of the true Volterra kernels nevertheless
give relative spectral continuity; no horizon value of exp(2zτ) is
ever required. This is a limiting-absorption statement at finite radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

lemma relative_continuous_integral {a b M : ℝ} {F : ℂ→ℝ→ℂ} {Ω : Set ℂ} (ab : a≤b)
    (m : ∀ z∈Ω,Measurable (F z)) (C : ∀ t∈Ioc a b,ContinuousOn (fun z=>F z t) Ω)
    (B : ∀ z∈Ω,∀ t∈Ioc a b,‖F z t‖≤M) :
    ContinuousOn (fun z=>∫t in a..b,F z t) Ω := by
  intro v hv
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with z hz using (m z hz).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz; apply ae_of_all; intro t e
    rw [uIoc_of_le ab] at e; exact B z hz t e
  · exact intervalIntegrable_const
  · apply ae_of_all; intro t e; rw [uIoc_of_le ab] at e; exact C t e v hv

variable {R b : ℝ} {S U τ : ℝ→ℝ} {Ω : Set ℂ}

lemma Window.relative_inner (W : Window R b S U τ Ω) {Y : ℂ→ℝ→ℂ} {K : ℝ}
    (C : ∀ z∈Ω,Continuous (Y z)) (D : ∀ x∈Ioc R b,ContinuousOn (fun z=>Y z x) Ω)
    (H : ∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K) {y : ℝ} (e : y∈Ioc R b) :
    ContinuousOn (fun z=>inner R b (phase z τ) (load z U) (Y z) y) Ω := by
  apply relative_continuous_integral e.1.le (M:=Real.exp (2*W.size*|τ y|)*(W.M*K))
  · intro z hz; exact (W.patches z hz).driving_meas (C z hz).continuousOn
  · intro x v
    have i:x∈Ioc R b:=⟨v.1,v.2.trans e.2⟩
    simpa only [driving,trim,if_pos i] using
      ((phase_parameter τ x).continuous.continuousOn.fun_mul ((load_parameter U x).continuous.continuousOn.fun_mul (D x i)))
  · intro z hz x v; let A:=W.patches z hz; have i:x∈Ioc R b:=⟨v.1,v.2.trans e.2⟩
    simp only [driving,trim,if_pos i,norm_mul]
    exact mul_le_mul ((A.order i e v.2).trans (phase_frequency_cap z (W.freqBound z hz) τ y))
      (mul_le_mul (A.bounded x i) (H z hz x i) (norm_nonneg _) A.cap)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le

lemma Window.relative_flux (W : Window R b S U τ Ω) {Y : ℂ→ℝ→ℂ} {K : ℝ}
    (C : ∀ z∈Ω,Continuous (Y z)) (D : ∀ x∈Ioc R b,ContinuousOn (fun z=>Y z x) Ω)
    (H : ∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K) {y : ℝ} (e : y∈Ioc R b) :
    ContinuousOn (fun z=>flux R b (phase z τ) (load z U) (principal S) (Y z) y) Ω := by
  simp only [flux,trim,if_pos e]
  exact (W.relative_inner C D H e).div ((phase_parameter τ y).continuous.continuousOn.mul continuousOn_const)
    (fun z hz=>mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ((W.patches z hz).positive e).ne'))

theorem Window.relative_picard (W : Window R b S U τ Ω) (a : ℂ) (n : ℕ) :
    ∀ x∈Icc R b,ContinuousOn (fun z=>physicalIterate R b S U τ a n z x) Ω := by
  induction n with
  | zero=>intro _ _; exact continuousOn_const
  | succ n ih=>
    intro x e
    let K:=2*‖a‖*weight (damping W.M W.c) R b
    have k0:0≤K:=mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos ..).le
    let Y:=physicalIterate R b S U τ a n
    have c:∀ z∈Ω,Continuous (Y z):=fun z hz=>W.iterate_cont a z hz n
    have h:∀ z∈Ω,∀ x∈Ioc R b,‖Y z x‖≤K:=fun z hz x p=>W.picard_uniform_cap a n hz p
    have d:∀ y∈Ioc R b,ContinuousOn (fun z=>Y z y) Ω:=fun y p=>ih y ⟨p.1.le,p.2⟩
    apply ContinuousOn.add continuousOn_const
    apply relative_continuous_integral e.1 (M:=W.M*K/W.c)
    · exact fun z hz=>(W.patches z hz).flux_meas (c z hz).continuousOn k0 (h z hz)
    · exact fun y p=>W.relative_flux c d h ⟨p.1,p.2.trans e.2⟩
    · exact fun z hz y _=>(W.patches z hz).flux_bound k0 (h z hz) y

theorem Window.relative_seed (W : Window R b S U τ Ω) (a : ℂ) {h : ℂ→ℝ→ℂ}
    (Q : ∀ z∈Ω,Solves R b (phase z τ) (load z U) (principal S) a (h z)) {x : ℝ} (ex : x∈Icc R b) :
    ContinuousOn (fun z=>h z x) Ω :=
  (W.uniform_at_radius Q ex).tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall (fun n=>W.relative_picard a n x ex)).frequently

#print axioms Window.relative_seed
end AdS4CFT3.Scalar.Thermal.Jost
