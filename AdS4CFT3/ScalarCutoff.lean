import AdS4CFT3.ScalarResonance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! The Δ=5/2 depth cutoff with a fixed reference-momentum subtraction.
No exchange of the z→0 and s→1 limits is postulated: quartic cancellation
supplies an actual integrable position-space dominator for both. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT CFT.Riesz MeasureTheory Filter Set Real
open scoped RealInnerProductSpace Topology
noncomputable section

def referenceSource (ξ : E3) (a : ℝ) (v : E3) := cosineSource (a • ξ) v-a^2*cosineSource ξ v

private theorem source_cont (ξ : E3) (a : ℝ) : Continuous (referenceSource ξ a) := by unfold referenceSource cosineSource; fun_prop
private theorem source_bound (ξ : E3) (a : ℝ) (v : E3) : |referenceSource ξ a v|≤1+a^2 := by
  have h (k : E3) : |cosineSource k v|≤1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  unfold referenceSource
  exact (abs_sub ..).trans (by rw [abs_mul,abs_of_nonneg (sq_nonneg a)]; nlinarith [h (a • ξ),mul_le_mul_of_nonneg_left (h ξ) (sq_nonneg a)])

private theorem source_increment (ξ : E3) (a : ℝ) (v : E3) :
    symmetricIncrement (referenceSource ξ a) 0 v =
      -2*(1-cosineSource (a • ξ) v)+2*a^2*(1-cosineSource ξ v) := by
  unfold symmetricIncrement referenceSource cosineSource
  simp; ring

private theorem cosine_error (t : ℝ) : |cos t-1+t^2/2| ≤ t^4/24 := by
  rw [abs_of_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x:=t)])]
  linarith [Real.cos_le_one_sub_sq_div_two_add_pow_four t]

private theorem quartic_increment (ξ : E3) (a : ℝ) : ∃ C : ℝ, 0≤C ∧
    ∀ v : E3, |symmetricIncrement (referenceSource ξ a) 0 v| ≤ C*‖v‖^4 := by
  let B := 2*(a^4+a^2)/24
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B*(2*π*‖ξ‖)^4, by positivity, fun v => ?_⟩
  let t := 2*π*⟪v,ξ⟫
  have hab : |t| ≤ (2*π*‖ξ‖)*‖v‖ := by
    dsimp [t]; rw [abs_mul,abs_of_pos (mul_pos (by norm_num) pi_pos)]
    calc
      _ ≤ 2*π*(‖v‖*‖ξ‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = _ := by ring
  let R := fun t : ℝ => cos t-1+t^2/2
  have he : symmetricIncrement (referenceSource ξ a) 0 v=2*(R (a*t)-a^2*R t) := by
    rw [source_increment]; unfold cosineSource; rw [real_inner_smul_right, show 2*π*(a*⟪v,ξ⟫)=a*t by dsimp [t]; ring]
    change -2*(1-cos (a*t))+2*a^2*(1-cos t)=_; dsimp [R]; ring
  have hR : |R (a*t)-a^2*R t| ≤ (a*t)^4/24 + a^2*(t^4/24) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    exact add_le_add (cosine_error _) (mul_le_mul_of_nonneg_left (cosine_error _) (sq_nonneg a))
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*((a*t)^4/24+a^2*(t^4/24)) := mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = B*|t|^4 := by rw [←abs_pow,abs_of_nonneg (by positivity : 0≤t^4)]; dsimp [B]; ring
    _ ≤ B*((2*π*‖ξ‖)*‖v‖)^4 := mul_le_mul_of_nonneg_left (by gcongr) hB
    _ = _ := by ring

private theorem density_power (d : ℝ) (f : E3→ℝ) (v : E3) :
    fractionalDensity d 0 f 0 v = power d v*symmetricIncrement f 0 v := by
  unfold fractionalDensity power; simp only [zero_pow (by decide : 2≠0),add_zero]
  rw [←rpow_natCast ‖v‖ 2,←rpow_mul (norm_nonneg _)]; push_cast; ring_nf

private theorem envelope {f : E3→ℝ} (hf : Continuous f) {C M : ℝ} (hC : 0≤C)
    (hq : ∀ v : E3, |symmetricIncrement f 0 v| ≤ C*‖v‖^4)
    (hM : ∀ v : E3, |f v|≤M) :
    ∃ G : E3→ℝ, Integrable G ∧ ∀ d : ℝ, 2≤d → d≤5/2 →
      ∀ v : E3, ‖fractionalDensity d 0 f 0 v‖≤G v := by
  let B := Metric.ball (0:E3) 1
  let near : E3→ℝ := fun v => C*‖v‖^(-(1:ℝ))
  let far : E3→ℝ := fun v => 16*M*kernelShape 2 v
  have hn_nn (v : E3) : 0≤near v := mul_nonneg hC (rpow_nonneg (norm_nonneg _) _)
  have hn : IntegrableOn near B := by
    apply integrableOn_ball_of_norm_le_rpow (C:=C) (α:=1) (by simp [E3]) (by simp [E3])
      (Eventually.of_forall (fun v => by rw [Real.norm_of_nonneg (hn_nn v)]))
    apply Measurable.aestronglyMeasurable; dsimp [near]; fun_prop
  have hfar : Integrable far := (kernelShape_integrable (d:=2) (by norm_num)).const_mul _
  have hBm : MeasurableSet B := measurableSet_ball
  refine ⟨fun v => B.indicator near v + Bᶜ.indicator far v, hn.integrable_indicator hBm |>.add (hfar.indicator hBm.compl), ?_⟩
  intro d hd2 hd5 v
  rw [density_power, norm_mul, Real.norm_of_nonneg (power_nonneg _ _)]
  change power d v * ‖symmetricIncrement f 0 v‖ ≤ B.indicator near v+Bᶜ.indicator far v
  by_cases hvr : v∈B
  · rw [indicator_of_mem hvr,indicator_of_notMem (by simpa using hvr : v∉Bᶜ),add_zero]
    by_cases hv0 : v=0
    · subst v; simp [symmetricIncrement,show f 0+f 0-2*f 0=0 by ring,near]
    have hp := norm_pos_iff.mpr hv0
    have hl : ‖v‖<1 := mem_ball_zero_iff.mp hvr
    have he : power d v ≤ ‖v‖^(-(5:ℝ)) := rpow_le_rpow_of_exponent_ge hp hl.le (by linarith)
    calc
      _ ≤ ‖v‖^(-(5:ℝ))*(C*‖v‖^4) := mul_le_mul he (hq v) (abs_nonneg _) (rpow_nonneg hp.le _)
      _ = near v := by dsimp [near]; rw [rpow_neg hp.le,rpow_neg hp.le]; norm_num; field_simp [hp.ne']
  · rw [indicator_of_notMem hvr,indicator_of_mem (by simpa using hvr : v∈Bᶜ),zero_add]
    have hr : 1≤‖v‖ := le_of_not_gt (fun h => hvr (mem_ball_zero_iff.mpr h))
    have hsq : 1≤‖v‖^2 := by nlinarith
    have hM0 := (abs_nonneg (f 0)).trans (hM 0)
    have hglob : |symmetricIncrement f 0 v| ≤ 4*M := by
      obtain ⟨h1,h2⟩ := abs_le.mp (hM (0+v)); obtain ⟨h3,h4⟩ := abs_le.mp (hM (0-v)); obtain ⟨h5,h6⟩ := abs_le.mp (hM 0)
      exact abs_le.mpr ⟨by unfold symmetricIncrement; linarith, by unfold symmetricIncrement; linarith⟩
    have ht : power d v ≤ 4*kernelShape 2 v := by
      calc
        _ ≤ ‖v‖^(-(4:ℝ)) := rpow_le_rpow_of_exponent_le hr (by linarith)
        _ ≤ 4*kernelShape 2 v := by
          unfold kernelShape; rw [Real.rpow_neg (norm_nonneg _),Real.rpow_neg (by positivity : (0:ℝ)≤1+‖v‖^2)]; norm_num
          rw [←one_div,←div_eq_mul_inv]; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (by positivity : 0≤3+‖v‖^2),sq_nonneg (‖v‖^2-1)]
    calc
      _ ≤ (4*kernelShape 2 v)*(4*M) := mul_le_mul ht hglob (abs_nonneg _)
        (mul_nonneg (by norm_num) (rpow_nonneg (by positivity) _))
      _ = far v := by dsimp [far]; ring

private def densityCoefficient (d : ℝ) (f : E3→ℝ) :=
  ((2*d-3)/(2*kernelMass d))*(∫ v : E3, fractionalDensity d 0 f 0 v)

private theorem density_meas (d : ℝ) {f : E3→ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fractionalDensity d 0 f 0) volume := by
  apply Measurable.aestronglyMeasurable; unfold fractionalDensity symmetricIncrement; fun_prop

private theorem coefficient_limit {f : E3→ℝ} (hf : Continuous f) {C M : ℝ} (hC : 0≤C)
    (hq : ∀ v : E3, |symmetricIncrement f 0 v| ≤ C*‖v‖^4) (hM : ∀ v : E3, |f v|≤M) :
    Integrable (fractionalDensity (5/2) 0 f 0) ∧
    Tendsto (fun s : ℝ => densityCoefficient (3/2+s) f) (𝓝[<] 1) (𝓝 (densityCoefficient (5/2) f)) := by
  obtain ⟨G,hG,hbound⟩ := envelope hf hC hq hM
  have hI := hG.mono' (density_meas (5/2) hf) (Eventually.of_forall (hbound (5/2) (by norm_num) le_rfl))
  refine ⟨hI,?_⟩
  have hδ : Tendsto (fun s:ℝ => 3/2+s) (𝓝[<] 1) (𝓝 (5/2)) := by
    have H : Continuous (fun s:ℝ => 3/2+s) := by fun_prop
    simpa only [show 3/(2:ℝ)+1=5/2 by norm_num] using H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1))
  have hnear : ∀ᶠ s : ℝ in 𝓝[<] 1, 1/2 < s := (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hlim (v : E3) : Tendsto (fun s:ℝ => fractionalDensity (3/2+s) 0 f 0 v) (𝓝[<] 1)
      (𝓝 (fractionalDensity (5/2) 0 f 0 v)) := by
    simp_rw [density_power]; unfold power
    by_cases hv : v=0
    · simp [hv,symmetricIncrement,show f 0+f 0-2*f 0=0 by ring]
    · have hnorm := (norm_pos_iff.mpr hv).ne'
      apply Tendsto.mul _ tendsto_const_nhds
      exact (Real.continuousAt_const_rpow hnorm).tendsto.comp ((tendsto_const_nhds.mul hδ).neg)
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure E3)) (l := 𝓝[<] (1:ℝ)) (F := fun s v => fractionalDensity (3/2+s) 0 f 0 v)
    (f := fractionalDensity (5/2) 0 f 0) G (Eventually.of_forall (fun s => density_meas _ hf)) (by
      filter_upwards [hnear,self_mem_nhdsWithin] with s h1 h2
      exact Eventually.of_forall (hbound _ (by linarith) (by change s<1 at h2; linarith))) hG (Eventually.of_forall hlim)
  have gamma_cont (y : ℝ) (hy : 0<y) : ContinuousAt Gamma y :=
    (Real.differentiableAt_Gamma (by intro n; linarith [Nat.cast_nonneg (α:=ℝ) n])).continuousAt
  have hm : Tendsto (fun s : ℝ => kernelMass (3/2+s)) (𝓝[<] 1) (𝓝 (kernelMass (5/2))) := by
    rw [kernelMass_gamma (by norm_num : (3/2:ℝ)<5/2)]
    have H := ((((gamma_cont _ (by norm_num : (0:ℝ)<5/2-3/2)).tendsto.comp
      (hδ.sub_const (3/2))).const_mul (π^(3/2:ℝ)))).div ((gamma_cont _ (by norm_num : (0:ℝ)<5/2)).tendsto.comp hδ)
      (Gamma_pos_of_pos (by norm_num : (0:ℝ)<5/2)).ne'
    apply H.congr'
    filter_upwards [hnear] with s hs
    exact (kernelMass_gamma (d:=3/2+s) (by linarith)).symm
  apply (Tendsto.div ((tendsto_const_nhds.mul hδ).sub_const 3)
    (tendsto_const_nhds.mul hm) (mul_ne_zero (by norm_num) (kernelMass_pos (by norm_num : (3/2:ℝ)<5/2)).ne')).mul hdc

private theorem subcritical_reference {s : ℝ} (hs : 0<s) (hs' : s<1) (ξ : E3) (a : ℝ) :
    densityCoefficient (3/2+s) (referenceSource ξ a) =
    canonicalFamily s (π^2*‖a • ξ‖^2)-a^2*canonicalFamily s (π^2*‖ξ‖^2) := by
  let d := 3/2+s
  let O := fun (k v : E3) => power d v*(1-cosineSource k v)
  have hO (k : E3) : Integrable (O k) := oscillation_integrable (by dsimp[d];linarith) (by dsimp[d]; linarith) k
  have hmoment (k : E3) : (∫ v, O k v)/kernelMass d= -spectralResponse s k := normalized_cosine_moment hs hs' k
  have hI : (∫ v : E3, fractionalDensity d 0 (referenceSource ξ a) 0 v) =
      (-2)*(∫ v, O (a • ξ) v) + (2*a^2)*(∫ v,O ξ v) := by
    calc
      _ = ∫ v : E3, (-2)*O (a • ξ) v + (2*a^2)*O ξ v := by
        apply integral_congr_ae; refine Eventually.of_forall (fun v => ?_)
        rw [density_power, source_increment]; dsimp [O]; ring
      _ = _ := by rw [integral_add ((hO _).const_mul (-2)) ((hO _).const_mul (2*a^2)),integral_const_mul,integral_const_mul]
  change ((2*d-3)/(2*kernelMass d))*(∫ v : E3, fractionalDensity d 0 (referenceSource ξ a) 0 v) = _
  calc
    _ = -(2*s)*((∫ v, O (a • ξ) v)/kernelMass d)+a^2*(2*s)*((∫ v,O ξ v)/kernelMass d) := by rw [hI,show 2*d-3=2*s by dsimp[d]; ring]; ring
    _ = _ := by rw [hmoment,hmoment,←canonicalFamily_matches hs,←canonicalFamily_matches hs]; ring

/-- Actual renormalized inward momentum at fixed Δ=5/2 after subtracting a
reference mode at all radial cutoffs. The reference has collinear physical
momentum with the observation mode; the local Hessian cancels before taking
z→0. This equals the dimensionally regulated logarithm, not merely its residue. -/
theorem resonant_cutoff_subtraction {a : ℝ} (ha : 0<a) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (subtractedRadialResponse (5/2) (sourcedField (5/2) (referenceSource ξ a) 0)) (𝓝[>] 0)
      (𝓝 (logResponse (π^2*‖a • ξ‖^2) (π^2*‖ξ‖^2))) := by
  obtain ⟨C,hC,hq⟩ := quartic_increment ξ a
  obtain ⟨hi,hD⟩ := coefficient_limit (source_cont ξ a) hC hq (source_bound ξ a)
  have hw : 0<π^2*‖ξ‖^2 := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hscale : π^2*‖a • ξ‖^2=a^2*(π^2*‖ξ‖^2) := by rw [norm_smul, Real.norm_of_nonneg ha.le]; ring
  have hwa : 0<π^2*‖a • ξ‖^2 := hscale ▸ mul_pos (sq_pos_of_pos ha) hw
  have hratio : (π^2*‖a • ξ‖^2)/(π^2*‖ξ‖^2) = a^2 := by rw [hscale,mul_div_cancel_right₀ _ hw.ne']
  have hdim : Tendsto (fun s : ℝ => densityCoefficient (3/2+s) (referenceSource ξ a)) (𝓝[<] 1)
      (𝓝 (logResponse (π^2*‖a • ξ‖^2) (π^2*‖ξ‖^2))) := by
    apply (resonant_subtracted_limit hwa hw).congr'
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs hs0
    rw [hratio]; exact (subcritical_reference hs0 hs ξ a).symm
  have he := tendsto_nhds_unique hD hdim
  rw [←he]
  exact canonical_fractional_response_of_integrable (by norm_num : (3/2:ℝ)<5/2) 0 (source_cont ξ a) (source_bound ξ a) hi

#print axioms resonant_cutoff_subtraction
end
end AdS4CFT3.Scalar
