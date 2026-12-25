import AdS4CFT3.TiltedTrialDensity

/-! # Pair and trap energies in the asymmetric trial probability
The exact logarithmic interaction is bounded by its known integral times
the L² norm of *any* continuous nonnegative L² trial density. This
avoids assuming independence after the true interacting gas is tilted. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology ENNReal

def densityLaw (f:ℝ→ℝ) : Measure ℝ := volume.withDensity (fun t=>ENNReal.ofReal (f t))
lemma density_expect {f:ℝ→ℝ} (hf:Continuous f) (hn:∀x,0≤f x) (g:ℝ→ℝ) :
    (∫t,g t ∂densityLaw f)=∫t,f t*g t := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal (by exact .of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
lemma density_integrable {f:ℝ→ℝ} (hf:Continuous f) (hn:∀x,0≤f x) (g:ℝ→ℝ) :
    Integrable g (densityLaw f) ↔ Integrable (fun t=>f t*g t) := by
  rw [densityLaw,integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal (by exact .of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem pair_of_density {f:ℝ→ℝ} (hf:Continuous f) (hn:∀x,0≤f x)
    (hI:Integrable (fun x=>f x^2)) {k:ℝ} (hk:0<k) :
    let U:=fun p:ℝ×ℝ=>interaction k (p.1-p.2)
    Integrable U ((densityLaw f).prod (densityLaw f)) ∧
      (∫p,U p ∂(densityLaw f).prod (densityLaw f))≤π^2*k*(∫x,f x^2) := by
  dsimp only
  let U(p:ℝ×ℝ):=interaction k (p.1-p.2)
  let M(p:ℝ×ℝ):=f p.1^2*U p
  let Q(p:ℝ×ℝ):=f p.1*f p.2*U p
  have Um : Measurable U := (interaction_measurable k).comp (measurable_fst.sub measurable_snd)
  have qM : Measurable Q := (((hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)).mul Um)
  have hswap (p:ℝ×ℝ) : U p.swap=U p := by dsimp only [U,Prod.fst_swap,Prod.snd_swap];unfold interaction;rw [abs_sub_comm]
  have hiM : Integrable M ((volume:Measure ℝ).prod volume) := by
    have h:=(measurePreserving_prod_sub (volume:Measure ℝ) volume).integrable_comp_of_integrable (hI.mul_prod (interaction_integrable hk))
    convert h using 1;funext p;dsimp only [M,U,Function.comp_apply];unfold interaction;rw [abs_sub_comm]
  have heM : (∫p,M p ∂(volume:Measure ℝ).prod volume)=π^2*k*(∫x,f x^2) := by
    rw [integral_prod _ hiM];simp only [M,U,integral_const_mul,integral_sub_left_eq_self,interaction_integral hk,integral_mul_const];ring
  have hQ(p:ℝ×ℝ) : Q p≤(M p+M p.swap)/2 := by
    dsimp only [Q,M,Prod.fst_swap];rw [hswap]
    nlinarith only [mul_nonneg (sq_nonneg (f p.1-f p.2)) (show 0≤U p from interaction_nonneg hk _)]
  have hIM : Integrable (fun p:ℝ×ℝ=>M p.swap) ((volume:Measure ℝ).prod volume) := hiM.swap
  have hIQ : Integrable Q ((volume:Measure ℝ).prod volume) :=
    ((hiM.add hIM).div_const 2).mono' qM.aestronglyMeasurable (.of_forall fun p=>by
       rw [Real.norm_of_nonneg (show 0≤Q p from mul_nonneg (mul_nonneg (hn _) (hn _)) (interaction_nonneg hk _))];exact hQ p)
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

def trialLaw (w A:ℝ) := densityLaw (density w A)
lemma probTrial {w A:ℝ} (hw:|w|<1) (hA:0<A) : IsProbabilityMeasure (trialLaw w A) where
  measure_univ := by
    rw [trialLaw,densityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal (rho_mass hw hA).1 (.of_forall (rho_nonneg hw A)),
      (rho_mass hw hA).2,ENNReal.ofReal_one]
lemma trial_le_vol {w A:ℝ} (hw:|w|<1) (hA:1≤A) : trialLaw w A≤volume :=
  (withDensity_mono (g:=(1:ℝ→ℝ≥0∞)) (.of_forall fun t=>ENNReal.ofReal_le_one.mpr (rho_le_one hw hA t))).trans withDensity_one.le

def pot (w t:ℝ) := AdS4CFT3.FermiGas.potential t-w*t/2
lemma pot_bounds {w:ℝ} (hw:|w|≤1) (t:ℝ) : 0≤pot w t ∧ pot w t≤trap w t/2+log 2 := by
  have H:=AdS4CFT3.FermiGas.potential_bounds t
  have P:=trap_nonneg hw t;unfold pot trap at *;constructor <;> linarith
lemma pot_meas (w:ℝ) : Measurable (pot w) := by unfold pot AdS4CFT3.FermiGas.potential;fun_prop
lemma pot_expect {w A:ℝ} (hw:|w|<1) (hA:0<A) :
    Integrable (pot w) (trialLaw w A) ∧ (∫t,pot w t ∂trialLaw w A)≤A/6+log 2 := by
  have := probTrial hw hA
  have ht : Integrable (trap w) (trialLaw w A) := by
    rw [trialLaw,density_integrable (rho_cont w A) (rho_nonneg hw A)]
    simpa only [mul_comm] using (rho_moment hw hA).1
  have hT : (∫t,trap w t ∂trialLaw w A)=A/3 := by
    rw [trialLaw,density_expect (rho_cont w A) (rho_nonneg hw A)]
    simpa only [mul_comm] using (rho_moment hw hA).2
  have hu := (ht.div_const 2).add (integrable_const (μ:=trialLaw w A) (log 2))
  have hi : Integrable (pot w) (trialLaw w A) := hu.mono' (pot_meas w).aestronglyMeasurable (.of_forall fun t=>by
    rw [Real.norm_of_nonneg (pot_bounds hw.le t).1];exact (pot_bounds hw.le t).2)
  have h:=integral_mono hi hu (fun t=>(pot_bounds hw.le t).2)
  change _≤(∫ t,trap w t/2+log 2 ∂trialLaw w A) at h
  rw [integral_add (ht.div_const 2) (integrable_const _),integral_div,hT,integral_const,probReal_univ,one_smul] at h
  exact ⟨hi,by linarith⟩
lemma pair_expect {w A k:ℝ} (hw:|w|<1) (hA:0<A) (hk:0<k) :
    let U:=fun p:ℝ×ℝ=>interaction k (p.1-p.2)
    Integrable U ((trialLaw w A).prod (trialLaw w A)) ∧
      (∫p,U p ∂(trialLaw w A).prod (trialLaw w A))≤π^2*k*(gap w*(2/(3*A))) := by
  have h:=pair_of_density (rho_cont w A) (rho_nonneg hw A) (rho_square hw hA).1 hk
  rw [(rho_square hw hA).2] at h;exact h

end AdS4CFT3.MassGas.Tilt
