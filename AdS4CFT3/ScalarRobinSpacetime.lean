import AdS4CFT3.ScalarRobinSmear

/-! The complete two-point OS form in mixed boundary spacetime, including
spatial wave packets rather than a single momentum mode. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem timeKernel_joint_measurable (s f c:ℝ):Measurable (fun z:ℝ×ℝ=>timeKernel s f c z.1 z.2) := by
  have h:Measurable (fun z:(ℝ×ℝ)×ℝ=>timeIntegrand s f c z.1.1 z.2 z.1.2) := by
    unfold timeIntegrand massiveTime massEnergy;exact ((density_measurable s f c).comp measurable_snd).mul (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable

theorem timeKernel_uniform_bound {s f c q d u:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hd:0<d)(hdu:d≤u):
    0≤timeKernel s f c q u ∧ timeKernel s f c q u≤1/(2*d*f) := by
  have hG:=Stieltjes_nonneg hs ht hf hc hq
  have hi:=timeIntegrand_slice hs ht hf hc hq (hd.trans_le hdu)
  refine ⟨integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    exact timeIntegrand_nonneg hs ht hc hq ht' f u
  · have H:timeKernel s f c q u ≤ ∫t in Ioi (0:ℝ),1/(2*d)*(density s f c t/(q+t)) := by
      apply integral_mono_ae hi (hG.1.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
      have hE:0<massEnergy q t:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht')
      have hmass:massiveTime (massEnergy q t) d≤1/(2*d)*(1/(q+t)):=by
        rw[←show (massEnergy q t)^2=q+t from sq_sqrt (add_pos_of_nonneg_of_pos hq ht').le];exact slice_bound hE hd
      calc
        _ ≤ _ := timeIntegrand_antitone hs ht hc hq ht' hd.le hdu f
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass (density_pos hs ht hc ht' f).le
        _ = _ := by ring
    rw[integral_const_mul,hG.2] at H;apply H.trans
    rw[one_div_mul_one_div];apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hc.le (rpow_nonneg hq _))) (by positivity)

variable {X P:Type*} [MeasurableSpace X] [MeasurableSpace P]

theorem smearedGram_bound {μ:Measure X}[SFinite μ]{s f c q δ:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hδ:0<δ)
    {τ:X→ℝ}(hτδ:∀u,δ≤τ u){a:X→ℂ}(hAI:Integrable a μ):
    ‖smearedGram μ s f c q τ a‖≤(1/(2*(δ+δ)*f))*(∫u,‖a u‖ ∂μ)^2 := by
  let C:=1/(2*(δ+δ)*f)
  have hb:∀ p:X×X,‖conj (a p.1)*a p.2*(timeKernel s f c q (τ p.1+τ p.2):ℂ)‖≤C*(‖a p.1‖*‖a p.2‖):=by
    intro p;have H:=timeKernel_uniform_bound hs ht hf hc hq (add_pos hδ hδ) (add_le_add (hτδ p.1) (hτδ p.2))
    rw[norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg H.1,mul_comm C]
    exact mul_le_mul_of_nonneg_left H.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have H:=norm_integral_le_of_norm_le ((hAI.norm.mul_prod hAI.norm).const_mul C) (Eventually.of_forall hb)
  unfold smearedGram;apply H.trans_eq;rw[integral_const_mul,integral_prod_mul (fun u=>‖a u‖) (fun u=>‖a u‖),pow_two]

private theorem generalGram_meas {K:ℝ×ℝ→ℝ}(hK:Measurable K){μ:Measure X}[SFinite μ]{q:P→ℝ}(hq:Measurable q){τ:X→ℝ}(hτ:Measurable τ){a:P→X→ℂ}(ha:Measurable (Function.uncurry a)):
    Measurable (fun p=>∫z:X×X,conj (a p z.1)*a p z.2*(K (q p,τ z.1+τ z.2):ℂ) ∂μ.prod μ) := by
  have h1:Measurable (fun w:P×(X×X)=>a w.1 w.2.1):=ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2:Measurable (fun w:P×(X×X)=>a w.1 w.2.2):=ha.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hT:Measurable (fun w:P×(X×X)=>K (q w.1,τ w.2.1+τ w.2.2)) :=
    hK.comp ((hq.comp measurable_fst).prodMk ((hτ.comp (measurable_fst.comp measurable_snd)).add (hτ.comp (measurable_snd.comp measurable_snd))))
  have hinner:Measurable (fun w:P×(X×X)=>conj (a w.1 w.2.1)*a w.1 w.2.2*(K (q w.1,τ w.2.1+τ w.2.2):ℂ)):=((Complex.continuous_conj.measurable.comp h1).mul h2).mul (Complex.measurable_ofReal.comp hT)
  exact (hinner.stronglyMeasurable.integral_prod_right' (ν:=μ.prod μ)).measurable

/-- Mixed spacetime OS positivity and Hilbert-norm representation for
every jointly measurable complex source in L²(momentum;L¹(time)),
a uniform positive time distance from the reflection plane. Take P=ℝ²,
q(p)=|p|², ν=Lebesgue to obtain the physical spatial momentum packet. -/
theorem spacetime_reflection_positivity {μ:Measure X}[SFinite μ]{ν:Measure P}{s f c δ:ℝ}
    (hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hδ:0<δ){q:P→ℝ}(hq:Measurable q)(hqn:∀p,0≤q p)
    {τ:X→ℝ}(hτ:Measurable τ)(hτδ:∀u,δ≤τ u){a:P→X→ℂ}(ha:Measurable (Function.uncurry a))
    (hAI:∀ᵐ p ∂ν,Integrable (a p) μ)(hL:Integrable (fun p=>(∫u,‖a p u‖ ∂μ)^2) ν):
    Integrable (fun p=>smearedGram μ s f c (q p) τ (a p)) ν ∧
    (∫p,smearedGram μ s f c (q p) τ (a p) ∂ν)=
      ((∫p,(∫t in Ioi (0:ℝ),density s f c t/(2*massEnergy (q p) t)*‖laplaceFeature μ τ (a p) (massEnergy (q p) t)‖^2) ∂ν:ℝ):ℂ) ∧
    0≤(∫p,smearedGram μ s f c (q p) τ (a p) ∂ν).re := by
  have hI:Integrable (fun p=>smearedGram μ s f c (q p) τ (a p)) ν:=
    (hL.const_mul (1/(2*(δ+δ)*f))).mono' (generalGram_meas (timeKernel_joint_measurable s f c) (μ:=μ) hq hτ ha).aestronglyMeasurable
      (hAI.mono (fun p hp=>smearedGram_bound hs ht hf hc (hqn p) hδ hτδ hp))
  have hgram(p:P)(hp:Integrable (a p) μ):=smeared_reflection_positivity hs ht hf hc (hqn p) hδ hτ hτδ (ha.comp (measurable_const.prodMk measurable_id)) hp
  refine ⟨hI,?_,?_⟩
  · rw[←integral_complex_ofReal];exact integral_congr_ae (hAI.mono (fun p hp=>(hgram p hp).1))
  · have hRe:(∫p,(smearedGram μ s f c (q p) τ (a p)).re ∂ν)=(∫p,smearedGram μ s f c (q p) τ (a p) ∂ν).re:=integral_re hI
    rw[←hRe];exact integral_nonneg_of_ae (hAI.mono (fun p hp=>(hgram p hp).2))

#print axioms spacetime_reflection_positivity
end
end AdS4CFT3.Scalar.RobinSpectral
