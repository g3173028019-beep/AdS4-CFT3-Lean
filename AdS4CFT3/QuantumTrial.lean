import AdS4CFT3.QuantumFreeEnergyLower
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic

/-! # Triangular product trial state for the exact finite-N boundary matrix model -/
noncomputable section
namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter
open scoped Topology ENNReal

def trial (A t : ℝ) : ℝ := tent A t/A^2
def trialMeasure (A : ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (trial A t))

theorem trial_nonneg (A t : ℝ) : 0 ≤ trial A t := by unfold trial tent; positivity
theorem trial_continuous (A : ℝ) : Continuous (trial A) := by unfold trial tent; fun_prop
theorem trial_le_one {A : ℝ} (hA : 1 ≤ A) (t : ℝ) : trial A t ≤ 1 := by
  have hA' : 0 < A := by linarith
  unfold trial tent
  apply (div_le_iff₀ (by positivity)).mpr
  apply max_le <;> nlinarith [abs_nonneg t,mul_nonneg hA'.le (sub_nonneg.mpr hA)]

private theorem quad (a b c A : ℝ) :
    (∫ t in (0:ℝ)..A, a+b*t+c*t^2) = a*A+b*A^2/2+c*A^3/3 := by
  let P (t : ℝ) := a*t+b*t^2/2+c*t^3/3
  have h : (∫ t in (0:ℝ)..A, a+b*t+c*t^2) = P A-P 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((by fun_prop :
      Continuous (fun t : ℝ => a+b*t+c*t^2)).intervalIntegrable ..)
    intro t _
    have h := (((hasDerivAt_id t).const_mul a).add ((((hasDerivAt_id t).pow 2).const_mul b).div_const 2)).add
      ((((hasDerivAt_id t).pow 3).const_mul c).div_const 3)
    apply (show HasDerivAt P _ t from h).congr_deriv
    dsimp; ring
  rw [h]; dsimp [P]; ring

private theorem even_clip {A : ℝ} (hA : 0 ≤ A) (f : ℝ → ℝ) :
    (∫ t : ℝ, (Iic A).indicator f |t|) = 2*(∫ t in (0:ℝ)..A, f t) := by
  rw [integral_comp_abs,setIntegral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hA]
  rfl

theorem trial_mass {A : ℝ} (hA : 0 < A) : (∫ t, trial A t) = 1 := by
  have hf : tent A = fun t => (Iic A).indicator (fun v : ℝ => A-v) |t| := by
    funext t
    by_cases h : |t| ≤ A <;> simp [tent,Set.indicator,h, sub_nonneg.mpr, le_of_not_ge]
  unfold trial; rw [integral_div,hf,even_clip hA.le]
  have hp (t : ℝ) : A-t=A+(-1)*t+0*t^2 := by ring
  simp_rw [hp,quad]
  field_simp; ring

theorem trial_moment {A : ℝ} (hA : 0 < A) : (∫ t, |t| *trial A t) = A/3 := by
  have hf : (fun t => |t| *tent A t) =
      fun t => (Iic A).indicator (fun v : ℝ => v*(A-v)) |t| := by
    funext t
    by_cases h : |t| ≤ A <;> simp [tent,Set.indicator,h, sub_nonneg.mpr, le_of_not_ge]
  unfold trial
  simp_rw [← mul_div_assoc]
  rw [integral_div,hf,even_clip hA.le]
  have hp (t : ℝ) : t*(A-t)=0+A*t+(-1)*t^2 := by ring
  simp_rw [hp,quad]; field_simp; ring

theorem trial_square {A : ℝ} (hA : 0 < A) : (∫ t, trial A t^2) = 2/(3*A) := by
  have hf : (fun t => tent A t^2) =
      fun t => (Iic A).indicator (fun v : ℝ => (A-v)^2) |t| := by
    funext t
    by_cases h : |t| ≤ A <;> simp [tent,Set.indicator,h, sub_nonneg.mpr, le_of_not_ge]
  unfold trial
  simp_rw [div_pow]
  rw [integral_div,hf,even_clip hA.le]
  have hp (t : ℝ) : (A-t)^2=A^2+(-2*A)*t+1*t^2 := by ring
  simp_rw [hp,quad]; field_simp; ring

theorem trial_integrable {A : ℝ} (hA : 0 < A) : Integrable (trial A) := by
  by_contra h; have h' := integral_undef h; rw [trial_mass hA] at h'; norm_num at h'

theorem trial_moment_integrable {A : ℝ} (hA : 0 < A) : Integrable (fun t => |t| *trial A t) := by
  by_contra h; have h' := integral_undef h; rw [trial_moment hA] at h'
  exact (by positivity : 0 < A/3).ne' h'

theorem trial_square_integrable {A : ℝ} (hA : 0 < A) : Integrable (fun t => trial A t^2) := by
  by_contra h; have h' := integral_undef h; rw [trial_square hA] at h'
  exact (by positivity : 0 < 2/(3*A)).ne' h'

theorem trial_probability {A : ℝ} (hA : 0 < A) : IsProbabilityMeasure (trialMeasure A) := by
  constructor
  rw [trialMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (trial_integrable hA) (.of_forall (trial_nonneg A)),
    trial_mass hA,ENNReal.ofReal_one]

theorem trial_measure_le {A : ℝ} (hA : 1 ≤ A) : trialMeasure A ≤ volume := by
  apply (withDensity_mono (g := (1 : ℝ → ℝ≥0∞)) _).trans (withDensity_one.le)
  exact .of_forall fun t => ENNReal.ofReal_le_one.mpr (trial_le_one hA t)

theorem trial_expect (A : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂trialMeasure A) = ∫ t, trial A t*f t := by
  rw [trialMeasure,integral_withDensity_eq_integral_toReal_smul (by fun_prop [trial,tent])
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp [ENNReal.toReal_ofReal (trial_nonneg _ _)]

theorem interaction_nonneg {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 ≤ interaction k t := by
  by_cases ht : t=0
  · simp [ht,interaction]
  · rw [←(interaction_hasSum hk ht).tsum_eq]
    exact tsum_nonneg (fun i => mode_nonneg _ _ _)

theorem interaction_measurable (k : ℝ) : Measurable (interaction k) := by
  unfold interaction
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop

private def trialMajor (k A : ℝ) (z : ℝ × ℝ) := trial A z.1 ^ 2*interaction k (z.1-z.2)
private def quadEnergy (k A : ℝ) (z : ℝ × ℝ) := trial A z.1 * trial A z.2 * interaction k (z.1-z.2)

private theorem trialMajor_integrable {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    Integrable (trialMajor k A) ((volume : Measure ℝ).prod volume) := by
  have hmeas : Measurable (trialMajor k A) := by
    exact (((trial_continuous A).measurable.comp measurable_fst).pow_const 2).mul
      ((interaction_measurable k).comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · exact .of_forall fun x => ((integrable_comp_sub_left _ x).2 (interaction_integrable hk)).const_mul _
  · have h (x : ℝ) : (∫ y, ‖trialMajor k A (x,y)‖) = trial A x^2*(Real.pi^2*k) := by
      simp only [trialMajor,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (interaction_nonneg hk _))]
      rw [integral_const_mul,integral_sub_left_eq_self,interaction_integral hk]
    simp_rw [h]
    exact (trial_square_integrable hA).mul_const _

private theorem trialMajor_integral {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    (∫ z, trialMajor k A z ∂(volume : Measure ℝ).prod volume) = Real.pi^2*k*(2/(3*A)) := by
  rw [integral_prod _ (trialMajor_integrable hk hA)]
  unfold trialMajor
  simp only [integral_const_mul,integral_sub_left_eq_self,interaction_integral hk,integral_mul_const,
    trial_square hA]
  ring

private theorem quadEnergy_le {k A : ℝ} (hk : 0 < k) (z : ℝ × ℝ) :
    quadEnergy k A z ≤ (trialMajor k A z + trialMajor k A z.swap)/2 := by
  unfold quadEnergy trialMajor
  simp only [Prod.fst_swap,Prod.snd_swap]
  have he : interaction k (z.2-z.1) = interaction k (z.1-z.2) := by unfold interaction; rw [abs_sub_comm]
  rw [he]
  nlinarith only [mul_nonneg (sq_nonneg (trial A z.1-trial A z.2)) (interaction_nonneg hk (z.1-z.2))]

private theorem quadEnergy_integrable {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    Integrable (quadEnergy k A) ((volume : Measure ℝ).prod volume) := by
  have hM := trialMajor_integrable hk hA
  have hswap : Integrable (fun z : ℝ×ℝ => trialMajor k A z.swap) ((volume : Measure ℝ).prod volume) :=
    hM.swap
  have hmeas : Measurable (quadEnergy k A) := by
    exact (((trial_continuous A).measurable.comp measurable_fst).mul
      ((trial_continuous A).measurable.comp measurable_snd)).mul
        ((interaction_measurable k).comp (measurable_fst.sub measurable_snd))
  apply ((hM.add hswap).div_const 2).mono' hmeas.aestronglyMeasurable
  exact .of_forall fun z => by
    rw [Real.norm_of_nonneg (show 0 ≤ quadEnergy k A z from
      mul_nonneg (mul_nonneg (trial_nonneg _ _) (trial_nonneg _ _)) (interaction_nonneg hk _))]
    exact quadEnergy_le hk z

private theorem quadEnergy_integral_le {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    (∫ z, quadEnergy k A z ∂(volume : Measure ℝ).prod volume) ≤ Real.pi^2*k*(2/(3*A)) := by
  have hM := trialMajor_integrable hk hA
  have hswap : Integrable (fun z : ℝ×ℝ => trialMajor k A z.swap) ((volume : Measure ℝ).prod volume) := hM.swap
  have h := integral_mono (quadEnergy_integrable hk hA) ((hM.add hswap).div_const 2) (quadEnergy_le hk)
  change _ ≤ (∫ z, (trialMajor k A z + trialMajor k A z.swap)/2 ∂(volume : Measure ℝ).prod volume) at h
  rw [integral_div,integral_add hM hswap,integral_prod_swap,trialMajor_integral hk hA] at h
  linarith only [h]


private theorem trial_density_measurable (A : ℝ) :
    Measurable (fun t => ENNReal.ofReal (trial A t)) := (trial_continuous A).measurable.ennreal_ofReal

private theorem pairDensity_fin (A : ℝ) (z : ℝ×ℝ) :
    ENNReal.ofReal (trial A z.1) * ENNReal.ofReal (trial A z.2) < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The two-particle trial expectation is controlled sharply by the integrated exact interaction
and the squared density, not by the weaker sup-density bound. -/
theorem trial_pair_energy {k A : ℝ} (hk : 0 < k) (hA : 0 < A) :
    let f := fun z : ℝ × ℝ => interaction k (z.1-z.2)
    Integrable f ((trialMeasure A).prod (trialMeasure A)) ∧
      (∫ z, f z ∂(trialMeasure A).prod (trialMeasure A)) ≤ Real.pi^2*k*(2/(3*A)) := by
  dsimp only
  unfold trialMeasure
  rw [prod_withDensity (trial_density_measurable A) (trial_density_measurable A)]
  have hmeas : Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (trial A z.1)*ENNReal.ofReal (trial A z.2)) :=
    ((trial_density_measurable A).comp measurable_fst).mul ((trial_density_measurable A).comp measurable_snd)
  rw [integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable (.of_forall (pairDensity_fin A)),
    integral_withDensity_eq_integral_toReal_smul hmeas (.of_forall (pairDensity_fin A))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (trial_nonneg _ _),smul_eq_mul]
  exact ⟨quadEnergy_integrable hk hA,quadEnergy_integral_le hk hA⟩

theorem trial_abs_moment {A : ℝ} (hA : 0 < A) :
    Integrable (fun t : ℝ => |t|) (trialMeasure A) ∧ (∫ t, |t| ∂trialMeasure A) = A/3 := by
  constructor
  · unfold trialMeasure
    rw [integrable_withDensity_iff_integrable_smul₀' (trial_density_measurable A).aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (trial_nonneg _ _),smul_eq_mul,mul_comm] using trial_moment_integrable hA
  · rw [trial_expect]
    simpa only [mul_comm] using trial_moment hA

theorem trial_potential_energy {A : ℝ} (hA : 0 < A) :
    Integrable AdS4CFT3.FermiGas.potential (trialMeasure A) ∧
    (∫ t, AdS4CFT3.FermiGas.potential t ∂trialMeasure A) ≤ A/6+Real.log 2 := by
  let := trial_probability hA
  have hm := trial_abs_moment hA
  have hu : Integrable (fun t : ℝ => |t|/2+Real.log 2) (trialMeasure A) :=
    (hm.1.div_const 2).add (integrable_const _)
  have hf : Integrable AdS4CFT3.FermiGas.potential (trialMeasure A) := by
    have hV : Measurable AdS4CFT3.FermiGas.potential := Real.measurable_log.comp
      (show Measurable (fun t : ℝ => 2*Real.cosh (t/2)) by fun_prop)
    apply hu.mono' hV.aestronglyMeasurable
    exact .of_forall fun t => by
      have h := AdS4CFT3.FermiGas.potential_bounds t
      rw [Real.norm_of_nonneg ((by positivity : 0 ≤ |t|/2).trans h.1)]
      exact h.2
  refine ⟨hf,?_⟩
  have he := integral_mono hf hu (fun t => (AdS4CFT3.FermiGas.potential_bounds t).2)
  rw [integral_add (hm.1.div_const 2) (integrable_const _),integral_div,hm.2,integral_const] at he
  simpa only [probReal_univ, one_smul,div_div,show (3:ℝ)*2=6 by norm_num] using he

#print axioms trial_pair_energy
end AdS4CFT3.QuantumGas
