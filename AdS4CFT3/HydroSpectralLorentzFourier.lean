import AdS4CFT3.HydroSpectralGlobalRNEuclideanContour
import AdS4CFT3.HydroDensityPeakProfiles

/-!
# Fourier cosine transform of one resolved hydrodynamic pole

The integral is reconstructed with the already checked right-half-plane
Cauchy kernel using the entire transfer (1−exp(−ts))/s. This avoids
ever assigning the Fourier transform of a Cauchy density by fiat.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Rectangle

def delayDifference (t : ℝ) (s : ℂ) := 1-Complex.exp (-(t:ℂ)*s)
def delayTransfer (t : ℝ) := dslope (delayDifference t) 0

theorem delay_analytic (t : ℝ) : holomorphicTrace (delayTransfer t) := by
  intro s _
  refine ⟨delayTransfer t,analyticAt_dslope.mpr ?_,EventuallyEq.rfl⟩
  exact analyticAt_const.fun_sub ((analyticAt_const.fun_mul analyticAt_id).cexp)

theorem delay_identity (t : ℝ) (s : ℂ) : s*delayTransfer t s=delayDifference t s := by
  by_cases n:s=0
  · simp [n,delayDifference]
  · rw [delayTransfer,dslope_of_ne _ n,slope_def_field,show delayDifference t 0=0 by simp [delayDifference],
      sub_zero,sub_zero,mul_div_cancel₀ _ n]

theorem delay_decay {t : ℝ} (p : 0≤t) :
    ∀s∈half,(1:ℝ)≤‖s‖ → ‖delayTransfer t s‖≤2/‖s‖ := by
  intro s h b
  have hp:0<‖s‖ := lt_of_lt_of_le zero_lt_one b
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm,←norm_mul,delay_identity,delayDifference]
  have e:‖Complex.exp (-(t:ℂ)*s)‖≤1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) h
  exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)

def cosineProbe (F : ℝ → ℝ) (t : ℝ) := ∫ω:ℝ,Real.cos (t*ω)*F ω

theorem cosine_integrable {F : ℝ → ℝ} (I : Integrable F) (t : ℝ) :
    Integrable (fun ω:ℝ=>Real.cos (t*ω)*F ω) :=
  I.bdd_mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (ae_of_all _ (fun ω=>show ‖Real.cos (t*ω)‖≤1 from Real.abs_cos_le_one _))

theorem line_transform (A : ℝ) {w t : ℝ} (wp : 0<w) (tp : 0≤t) :
    cosineProbe (line A w) t=Real.pi*A*Real.exp (-t*w) := by
  let G:=delayTransfer t
  let χ:=fun ω:ℝ=> -G (point 0 ω)
  have E:=(euclidean_integral (f:=G) (χ:=χ) (delay_analytic t) (by norm_num : (0:ℝ)≤2) wp
    (delay_decay tp) (fun ω=>by simp [χ])).2
  have g:(G (w:ℂ)).re=(1-Real.exp (-t*w))/w := by
    have h:=congrArg Complex.re (delay_identity t (w:ℂ))
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,delayDifference,
      Complex.sub_re,Complex.one_re,←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp] at h
    apply (eq_div_iff wp.ne').mpr; change _=1-Real.exp (-t*w)
    simpa only [G,mul_comm w] using h
  have e (ω:ℝ) : ω*(χ ω).im=1-Real.cos (t*ω) := by
    have h:=congrArg Complex.re (delay_identity t (point 0 ω))
    simp only [Complex.mul_re,point_re,point_im,zero_mul,zero_sub,delayDifference,Complex.sub_re,
      Complex.one_re,Complex.exp_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,mul_zero,zero_mul,sub_zero,add_zero,Real.exp_zero,one_mul,
      neg_mul,Real.cos_neg] at h
    unfold χ; rw [Complex.neg_im,mul_neg]; exact h
  simp_rw [e] at E; rw [g] at E
  let F:=line A w
  have pointwise (ω:ℝ) : F ω-Real.cos (t*ω)*F ω=(A*w)*((1-Real.cos (t*ω))/(ω^2+w^2)) := by
    unfold F line; rw [add_comm (ω^2) (w^2)]; ring
  have eq:=integral_sub (line_integrable A wp) (cosine_integrable (line_integrable A wp) t)
  change (∫ω:ℝ,F ω-Real.cos (t*ω)*F ω)=(∫ω:ℝ,F ω)-cosineProbe F t at eq
  simp_rw [pointwise] at eq; rw [integral_const_mul,E,line_mass A wp] at eq
  change cosineProbe F t=_; field_simp [wp.ne'] at eq
  linear_combination (norm:=ring) eq

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
