import AdS4CFT3.HydroDensityPeakProfiles
import AdS4CFT3.HydroDensityStaticDispersion

/-!
# A constructive passive resonance satisfying unsubtracted static dispersion

An explicit retarded response with poles at ±δ−iη is holomorphic in the
upper half plane. Its two individually non-integrable Hilbert-transform
pieces must not be integrated separately at infinity. Instead we exhibit
one convergent primitive, prove absolute integrability of Im χ/ω and
recover the static susceptibility. This is an independent oscillator
model, **not** a claimed global continuation of the RN radial solution.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.Dispersive

def polePair (δ η : ℝ) (z : ℂ) : ℂ :=
  1/((δ:ℂ)-z-I*(η:ℂ)) - 1/(-(δ:ℂ)-z-I*(η:ℂ))

def den (δ η ω : ℝ) : ℝ := (ω-δ)^2+η^2
def kernel (δ η ω : ℝ) : ℝ := 4*δ*η/(den δ η ω*den (-δ) η ω)
def static (δ η : ℝ) := 2*δ/(δ^2+η^2)

theorem den_pos (δ ω : ℝ) {η : ℝ} (ep : 0<η) : 0<den δ η ω :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ep)

theorem pair_holomorphic (δ : ℝ) {η : ℝ} (ep : 0<η) {z : ℂ} (zp : 0≤z.im) :
    AnalyticAt ℂ (polePair δ η) z := by
  have non (x : ℝ) : (x:ℂ)-z-I*(η:ℂ)≠0 := by
    intro hz
    have b := congrArg Complex.im hz
    simp [Complex.mul_im] at b
    linarith
  unfold polePair
  apply AnalyticAt.sub
  · fun_prop (disch := exact non δ)
  · fun_prop (disch := exact_mod_cast non (-δ))

theorem boundary_absorption (δ η ω : ℝ) :
    (polePair δ η (ω:ℂ)).im=η/den δ η ω-η/den (-δ) η ω := by
  unfold polePair den
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf

theorem static_value (δ η : ℝ) :
    (polePair δ η 0).re=static δ η := by
  unfold polePair static
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf

theorem divided (δ : ℝ) {η ω : ℝ} (ep : 0<η) (wn : ω≠0) :
    (polePair δ η (ω:ℂ)).im/ω=kernel δ η ω := by
  rw [boundary_absorption]
  unfold kernel
  field_simp [wn,(den_pos δ ω ep).ne',(den_pos (-δ) ω ep).ne']
  unfold den; ring

theorem passive {δ η : ℝ} (dp : 0≤δ) (ep : 0<η) (ω : ℝ) :
    0 ≤ kernel δ η ω := by
  unfold kernel
  exact div_nonneg (by positivity) (mul_pos (den_pos _ _ ep) (den_pos _ _ ep)).le

theorem kernel_integrable (δ : ℝ) {η : ℝ} (ep : 0<η) : Integrable (kernel δ η) := by
  let b := fun ω : ℝ => (4*|δ|/η^2)*line 1 η (ω-δ)
  have ib : Integrable b := by
    have t := ((line_integrable (1:ℝ) ep).comp_add_right (-δ)).const_mul (4*|δ|/η^2)
    simpa only [sub_eq_add_neg,b] using t
  have cm : Continuous (kernel δ η) := by
    have C (x : ℝ) : Continuous (den x η) := by unfold den; fun_prop
    exact continuous_const.div ((C δ).mul (C (-δ))) (fun ω =>
      mul_ne_zero (den_pos δ ω ep).ne' (den_pos (-δ) ω ep).ne')
  apply ib.mono' cm.aestronglyMeasurable
  refine ae_of_all _ (fun ω => ?_)
  have n₁ := den_pos δ ω ep
  have n₂ := den_pos (-δ) ω ep
  change ‖4*δ*η/(den δ η ω*den (-δ) η ω)‖ ≤ (4*|δ|/η^2)*(1*η/(η^2+(ω-δ)^2))
  rw [add_comm (η^2) ((ω-δ)^2)]
  change _ ≤ (4*|δ|/η^2)*(1*η/(den δ η ω))
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos ep,abs_of_pos (mul_pos n₁ n₂)]
  apply (div_le_iff₀ (mul_pos n₁ n₂)).mpr
  have sq : η^2 ≤ den (-δ) η ω := by unfold den; linarith [sq_nonneg (ω- -δ)]
  have low := mul_le_mul_of_nonneg_left sq (show 0≤4*|δ| * η by positivity)
  field_simp [n₁.ne',ep.ne']; nlinarith [low]

def logGap (δ η ω : ℝ) := Real.log (den (-δ) η ω) - Real.log (den δ η ω)
def primitive (δ η ω : ℝ) :=
  (δ*(Real.arctan ((ω-δ)/η)+Real.arctan ((ω+δ)/η))+(η/2)*logGap δ η ω)/(δ^2+η^2)

private theorem angle_deriv (δ ω : ℝ) {η : ℝ} (ep : 0<η) :
    HasDerivAt (fun x : ℝ => Real.arctan ((x-δ)/η)) (η/den δ η ω) ω := by
  have t := (((hasDerivAt_id' ω).sub_const δ).div_const η).arctan
  apply t.congr_deriv
  have a : 1+((ω-δ)/η)^2≠0 := by positivity
  have b := (den_pos δ ω ep).ne'
  unfold den at *
  field_simp [a,b,ep.ne']; ring

private theorem log_deriv (δ ω : ℝ) {η : ℝ} (ep : 0<η) :
    HasDerivAt (fun x => Real.log (den δ η x)) (2*(ω-δ)/den δ η ω) ω := by
  have d : HasDerivAt (den δ η) (2*(ω-δ)) ω := by
    apply ((((hasDerivAt_id' ω).sub_const δ).fun_pow 2).add_const (η^2)).congr_deriv
    ring
  exact d.log (den_pos _ _ ep).ne'

theorem primitive_deriv (δ ω : ℝ) {η : ℝ} (ep : 0<η) :
    HasDerivAt (primitive δ η) (kernel δ η ω) ω := by
  have m := angle_deriv δ ω ep
  have p : HasDerivAt (fun x => Real.arctan ((x+δ)/η)) (η/den (-δ) η ω) ω := by
    simpa only [sub_neg_eq_add] using angle_deriv (-δ) ω ep
  have lg := (log_deriv (-δ) ω ep).fun_sub (log_deriv δ ω ep)
  have f := (((m.fun_add p).const_mul δ).fun_add (lg.const_mul (η/2))).div_const (δ^2+η^2)
  apply f.congr_deriv
  have dn : δ^2+η^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ep)).ne'
  unfold kernel
  field_simp [(den_pos δ ω ep).ne',(den_pos (-δ) ω ep).ne',dn]
  unfold den; ring

/-- The logarithms are taken as a ratio before passing to infinity. Their
individual limits need not be finite. -/
theorem logGap_limit (δ : ℝ) {η : ℝ} (ep : 0<η) :
    Tendsto (logGap δ η) atTop (𝓝 0) := by
  let R := fun t : ℝ => ((1+δ*t)^2+(η*t)^2)/((1-δ*t)^2+(η*t)^2)
  have C : ContinuousAt R 0 := by unfold R; fun_prop (disch := norm_num)
  have R0 : R 0=1 := by simp [R]
  have t := C.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [R0] at t
  have z := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp t
  rw [Real.log_one] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  unfold logGap
  rw [←Real.log_div (den_pos _ _ ep).ne' (den_pos _ _ ep).ne']
  change Real.log (R x⁻¹)=_
  congr 1
  unfold R den
  field_simp [xp.ne']; ring

theorem primitive_pos_limit (δ : ℝ) {η : ℝ} (ep : 0<η) :
    Tendsto (primitive δ η) atTop (𝓝 (δ*π/(δ^2+η^2))) := by
  have xs (z : ℝ) : Tendsto (fun x : ℝ => (x+z)/η) atTop atTop := by
    simpa only [div_eq_mul_inv,id_eq] using
      Filter.Tendsto.atTop_mul_const (inv_pos.mpr ep) (tendsto_atTop_add_const_right _ z tendsto_id)
  have atan := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have a := atan.comp (xs (-δ))
  have b := atan.comp (xs δ)
  have g := logGap_limit δ ep
  have f := (((a.add b).const_mul δ).add (g.const_mul (η/2))).div_const (δ^2+η^2)
  convert f using 2
  · rfl
  · ring

theorem primitive_odd (δ η ω : ℝ) : primitive δ η (-ω)= -primitive δ η ω := by
  have negD (d : ℝ) : den d η (-ω)=den (-d) η ω := by unfold den; ring
  unfold primitive logGap
  rw [negD,negD,neg_neg,show (-ω-δ)/η= -((ω+δ)/η) by ring,
    show (-ω+δ)/η= -((ω-δ)/η) by ring,Real.arctan_neg,Real.arctan_neg]
  ring

/-- Unsubtracted dispersion with the retarded normalization. The
measurable function at ω=0 is immaterial to this Lebesgue integral. -/
theorem kernel_mass (δ : ℝ) {η : ℝ} (ep : 0<η) :
    (∫ ω, kernel δ η ω)=π*static δ η := by
  have tp := primitive_pos_limit δ ep
  have tn := (tp.comp tendsto_neg_atBot_atTop).neg
  have b : Tendsto (primitive δ η) atBot (𝓝 (-(δ*π/(δ^2+η^2)))) := by
    simpa only [Function.comp_def,primitive_odd,neg_neg] using tn
  have m := integral_of_hasDerivAt_of_tendsto (fun ω => primitive_deriv δ ω ep)
    (kernel_integrable δ ep) b tp
  rw [m]; unfold static; ring

end AdS4CFT3.Planar.Hydro.Spectral.Dispersive
