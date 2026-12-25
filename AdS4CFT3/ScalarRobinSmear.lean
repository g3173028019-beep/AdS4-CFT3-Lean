import AdS4CFT3.ScalarRobinReflection

/-! Two-point reflection positivity for actual time smearings. Fubini
is justified by an integrable product majorant rather than assumed. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem timeIntegrand_nonneg {s c t q:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hq:0≤q)(hT:0<t)(f τ:ℝ):
    0≤timeIntegrand s f c q t τ :=
  mul_nonneg (density_pos hs ht hc hT f).le (massiveTime_nonneg (sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq hT)) τ)

theorem timeIntegrand_antitone {s c q t u v:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hq:0≤q)(hT:0<t)(hu:0≤u)(huv:u≤v)(f:ℝ):
    timeIntegrand s f c q t v ≤ timeIntegrand s f c q t u := by
  have hE:0<massEnergy q t:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq hT)
  unfold timeIntegrand massiveTime;apply mul_le_mul_of_nonneg_left _ (density_pos hs ht hc hT f).le
  apply div_le_div_of_nonneg_right _ (by positivity);rw[abs_of_nonneg hu,abs_of_nonneg (hu.trans huv)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr hE.le))

variable {X:Type*} [MeasurableSpace X]
def smearedGram (μ:Measure X)(s f c q:ℝ)(τ:X→ℝ)(a:X→ℂ):ℂ:=
  ∫p:X×X,conj (a p.1)*a p.2*(timeKernel s f c q (τ p.1+τ p.2):ℂ) ∂μ.prod μ
def laplaceFeature (μ:Measure X)(τ:X→ℝ)(a:X→ℂ)(E:ℝ):ℂ:=
  ∫u,a u*(exp (-E*τ u):ℝ) ∂μ

private theorem smear_majorant {μ:Measure X}[SFinite μ]{s f c q δ:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hδ:0<δ)
    {τ:X→ℝ}(hτ:Measurable τ)(hτδ:∀u,δ≤τ u){a:X→ℂ}(ha:Measurable a)(hAI:Integrable a μ):
    Integrable (fun w:ℝ×(X×X)=>conj (a w.2.1)*a w.2.2*(timeIntegrand s f c q w.1 (τ w.2.1+τ w.2.2):ℂ))
      ((volume.restrict (Ioi 0)).prod (μ.prod μ)) := by
  have hM:Integrable (fun w:ℝ×(X×X)=>timeIntegrand s f c q w.1 (δ+δ)*(‖a w.2.1‖*‖a w.2.2‖))
      ((volume.restrict (Ioi 0)).prod (μ.prod μ)) :=
    (timeIntegrand_slice hs ht hf hc hq (add_pos hδ hδ)).mul_prod (hAI.norm.mul_prod hAI.norm)
  apply hM.mono'
  · have hm:= (timeIntegrand_meas hs f c q).comp (measurable_fst.prodMk ((hτ.comp (measurable_fst.comp measurable_snd)).add (hτ.comp (measurable_snd.comp measurable_snd))))
    apply Measurable.aestronglyMeasurable
    exact (((Complex.continuous_conj.measurable.comp ha).comp (measurable_fst.comp measurable_snd)).mul (ha.comp (measurable_snd.comp measurable_snd))).mul (Complex.measurable_ofReal.comp hm)
  · have hp:∀ᵐ w:ℝ×(X×X) ∂(volume.restrict (Ioi 0)).prod (μ.prod μ),0<w.1:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [hp] with w hw
    rw[norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (timeIntegrand_nonneg hs ht hc hq hw _ _),mul_comm (timeIntegrand _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (timeIntegrand_antitone hs ht hc hq hw (add_nonneg hδ.le hδ.le) (add_le_add (hτδ _) (hτδ _)) f) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact time-smeared Hilbert norm. The index measure can be Lebesgue
time restricted to any positive-time support, discrete points, or both.
Only an L¹ amplitude and positive distance from the reflection plane are required. -/
theorem smeared_reflection_positivity {μ:Measure X}[SFinite μ]{s f c q δ:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hδ:0<δ)
    {τ:X→ℝ}(hτ:Measurable τ)(hτδ:∀u,δ≤τ u){a:X→ℂ}(ha:Measurable a)(hAI:Integrable a μ):
    smearedGram μ s f c q τ a =
      ((∫t in Ioi (0:ℝ),density s f c t/(2*massEnergy q t)*‖laplaceFeature μ τ a (massEnergy q t)‖^2:ℝ):ℂ) ∧
    0≤(smearedGram μ s f c q τ a).re := by
  let Z:=fun (t:ℝ)(p:X×X)=>conj (a p.1)*a p.2*(timeIntegrand s f c q t (τ p.1+τ p.2):ℂ)
  have hI:Integrable (Function.uncurry Z) ((volume.restrict (Ioi 0)).prod (μ.prod μ)):=smear_majorant hs ht hf hc hq hδ hτ hτδ ha hAI
  have H(t:ℝ):(∫p:X×X,Z t p ∂μ.prod μ)=((density s f c t/(2*massEnergy q t)*‖laplaceFeature μ τ a (massEnergy q t)‖^2:ℝ):ℂ) := by
    let E:=massEnergy q t;let b:=fun u=>a u*(exp (-E*τ u):ℝ)
    have hel(p:X×X):Z t p=((density s f c t/(2*E):ℝ):ℂ)*(conj (b p.1)*b p.2) := by
      unfold Z timeIntegrand massiveTime;rw[abs_of_pos (add_pos (hδ.trans_le (hτδ _)) (hδ.trans_le (hτδ _))),mul_add,Real.exp_add]
      unfold b E;rw[map_mul,Complex.conj_ofReal];push_cast;ring
    simp_rw[hel,integral_const_mul]
    rw[integral_prod_mul (fun u=>conj (b u)) b,integral_conj]
    rw[Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self];rfl
  have he:smearedGram μ s f c q τ a =
      ((∫t in Ioi (0:ℝ),density s f c t/(2*massEnergy q t)*‖laplaceFeature μ τ a (massEnergy q t)‖^2:ℝ):ℂ) := by
    calc
      _ = ∫p:X×X,(∫t in Ioi (0:ℝ),Z t p) ∂μ.prod μ := by
        apply integral_congr_ae;filter_upwards with p;simp only[smearedGram,Z,timeKernel,integral_const_mul,integral_complex_ofReal]
      _ = ∫t in Ioi (0:ℝ),∫p:X×X,Z t p ∂μ.prod μ := (integral_integral_swap hI).symm
      _ = _ := by simp_rw[H,integral_complex_ofReal]
  refine ⟨he,?_⟩;rw[he,Complex.ofReal_re];apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
  exact mul_nonneg (div_nonneg (density_pos hs ht hc ht' f).le (mul_nonneg (by norm_num) (sqrt_nonneg _))) (sq_nonneg _)

#print axioms smeared_reflection_positivity
end
end AdS4CFT3.Scalar.RobinSpectral
