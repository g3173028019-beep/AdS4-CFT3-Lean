import AdS4CFT3.RealMassCoercivity
import AdS4CFT3.TiltedTrialPair
/-! # Exact integrated physical real-mass interaction and trial-measure bound -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set Tilt
open scoped Topology ENNReal

def pair (k a t:ℝ) := interaction k t+corr a (t/k)
lemma pair_nonneg {k:ℝ} (hk:0<k) (a t:ℝ) : 0≤pair k a t := add_nonneg (interaction_nonneg hk _) (corr_nonneg _ _)
lemma pair_meas (k a:ℝ) : Measurable (pair k a) := (interaction_measurable k).add ((corr_cont a).measurable.comp (measurable_id.div_const k))
lemma pair_even (k a t:ℝ) : pair k a (-t)=pair k a t := by simp [pair,interaction,neg_div,corr_even]
lemma pair_parts {k a:ℝ} (hk:0<k) (ha:0≤a) : Integrable (pair k a) ∧ (∫t,pair k a t)=full k a := by
  have he:Integrable (fun t:ℝ=>corr a (t/k)) := by
    simpa [div_eq_inv_mul] using (integrable_comp_mul_left_iff (corr a) (R:=k⁻¹) (inv_ne_zero hk.ne')).mpr (corr_int ha)
  have hmass:(∫t:ℝ,corr a (t/k))=k*(4*a^2) := by
    simp only [div_eq_inv_mul,Measure.integral_comp_mul_left,inv_inv,abs_of_pos hk,smul_eq_mul,corr_mass ha]
  refine ⟨(interaction_integrable hk).add he,?_⟩
  unfold pair full extra;rw [integral_add (interaction_integrable hk) he,interaction_integral hk,hmass];ring

theorem kernel_trial {f:ℝ→ℝ} (hf:Continuous f) (hn:∀x,0≤f x)
    (hI:Integrable (fun x=>f x^2)) (W:ℝ→ℝ) (wm:Measurable W) (wI:Integrable W) (wn:∀x,0≤W x) (we:∀x,W (-x)=W x) :
    let U:=fun p:ℝ×ℝ=>W (p.1-p.2)
    Integrable U ((densityLaw f).prod (densityLaw f)) ∧
      (∫p,U p ∂(densityLaw f).prod (densityLaw f))≤(∫t,W t)*(∫x,f x^2) := by
  dsimp only
  let U(p:ℝ×ℝ):=W (p.1-p.2)
  let M(p:ℝ×ℝ):=f p.1^2*U p
  let Q(p:ℝ×ℝ):=f p.1*f p.2*U p
  have Um : Measurable U := wm.comp (measurable_fst.sub measurable_snd)
  have qM : Measurable Q := (((hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)).mul Um)
  have hswap (p:ℝ×ℝ) : U p.swap=U p := by dsimp only [U,Prod.fst_swap,Prod.snd_swap];rw [show p.2-p.1= -(p.1-p.2) by ring,we]
  have hiM : Integrable M ((volume:Measure ℝ).prod volume) := by
    have h:=(measurePreserving_prod_sub (volume:Measure ℝ) volume).integrable_comp_of_integrable (hI.mul_prod wI)
    convert h using 1;funext p;dsimp only [M,U,Function.comp_apply];rw [←neg_sub,we]
  have heM : (∫p,M p ∂(volume:Measure ℝ).prod volume)=(∫t,W t)*(∫x,f x^2) := by
    rw [integral_prod _ hiM];simp only [M,U,integral_const_mul,integral_sub_left_eq_self,integral_mul_const];ring
  have hQ(p:ℝ×ℝ) : Q p≤(M p+M p.swap)/2 := by
    dsimp only [Q,M,Prod.fst_swap];rw [hswap]
    nlinarith only [mul_nonneg (sq_nonneg (f p.1-f p.2)) (show 0≤U p from wn _)]
  have hIM : Integrable (fun p:ℝ×ℝ=>M p.swap) ((volume:Measure ℝ).prod volume) := hiM.swap
  have hIQ : Integrable Q ((volume:Measure ℝ).prod volume) :=
    ((hiM.add hIM).div_const 2).mono' qM.aestronglyMeasurable (.of_forall fun p=>by
       rw [Real.norm_of_nonneg (show 0≤Q p from mul_nonneg (mul_nonneg (hn _) (hn _)) (wn _))];exact hQ p)
  have heQ:=integral_mono hIQ ((hiM.add hIM).div_const 2) hQ
  change _≤(∫p:ℝ×ℝ,(M p+M p.swap)/2 ∂(volume:Measure ℝ).prod volume) at heQ
  rw [integral_div,integral_add hiM hIM,integral_prod_swap,heM] at heQ
  have hd := hf.measurable.ennreal_ofReal
  unfold densityLaw;rw [prod_withDensity hd hd]
  have hd2 : Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (f p.1)*ENNReal.ofReal (f p.2)) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have hfin : ∀p:ℝ×ℝ,ENNReal.ofReal (f p.1)*ENNReal.ofReal (f p.2)<∞ := fun _=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hd2 (.of_forall hfin),
    integral_withDensity_eq_integral_toReal_smul hd2 (.of_forall hfin)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  exact ⟨hIQ,by linarith only [heQ]⟩


lemma pair_expectation {k a A:ℝ} (hk:0<k) (ha:0≤a) (hA:0<A) :
    let U:=fun z:ℝ×ℝ=>pair k a (z.1-z.2)
    Integrable U ((trialMeasure A).prod (trialMeasure A)) ∧
      (∫z,U z ∂(trialMeasure A).prod (trialMeasure A))≤full k a*(2/(3*A)) := by
  have h:=kernel_trial (trial_continuous A) (trial_nonneg A) (trial_square_integrable hA) (pair k a) (pair_meas k a) (pair_parts hk ha).1 (pair_nonneg hk _) (pair_even k a)
  rw [(pair_parts hk ha).2,trial_square hA] at h;exact h
end AdS4CFT3.MassGas.RealMass
