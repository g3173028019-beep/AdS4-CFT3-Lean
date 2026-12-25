import AdS4CFT3.ScalarSeparated
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Renormalized position-space response *at* the source. In the open
alternate-quantization window the symmetric two-point subtraction is an
ordinary, absolutely convergent integral, not merely a formal PV. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Symmetrization is essential: it removes the odd first-order term at x. -/
def symmetricIncrement (f : E3 → ℝ) (x v : E3) : ℝ := f (x+v)+f (x-v)-2*f x

def fractionalDensity (d z : ℝ) (f : E3 → ℝ) (x v : E3) : ℝ :=
  (‖v‖^2+z^2)^(-d)*symmetricIncrement f x v

private def P (d z : ℝ) (v : E3) : ℝ := z^(2*d-3)*(‖v‖^2+z^2)^(-d)/kernelMass d

private theorem peak_translate (d : ℝ) {z : ℝ} (hz : 0 < z) (x v : E3) :
    boundaryPeak d z x (x+v) = P d z v := by
  have hpos : 0 < ‖v‖^2+z^2 := by positivity
  rw [boundaryPeak, scalarBulkKernel_formula d hz, dist_eq_norm]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  rw [Real.div_rpow hz.le hpos.le, div_eq_mul_inv (z^d), ←Real.rpow_neg hpos.le,
    ←mul_assoc, ←Real.rpow_add hz, show d-3+d=2*d-3 by ring]
  rfl

private theorem massP {d z : ℝ} (hd : 3/2<d) (hz : 0<z) : (∫ v, P d z v)=1 := by
  simpa only [zero_add] using (show (∫ v : E3, P d z v)=1 from calc
    (∫ v, P d z v) = ∫ v : E3, boundaryPeak d z 0 (0+v) := by simp_rw [peak_translate d hz]
    _ = 1 := by simpa using boundaryPeak_integral hd hz (0:E3))

/-- Exact finite-depth subtracted convolution; no limit has been taken. -/
theorem fractional_response_identity {d z M : ℝ} (hd : 3/2 < d) (hz : 0<z) (x : E3)
    {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) :
    ((z^(d-3)*sourcedField d f x z)-f x)/z^(2*d-3) =
      (1/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d z f x v := by
  have hn := massP hd hz
  have hp := integrable_of_integral_eq_one hn
  have ha : Integrable (fun v : E3 => P d z v*f (x+v)) :=
    hp.mul_bdd (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (fun v => hM (x+v)))
  have hb : Integrable (fun v : E3 => P d z v*f (x-v)) :=
    hp.mul_bdd (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (fun v => hM (x-v)))
  have he : (∫ v : E3, P d z v*f (x-v))=∫ v : E3, P d z v*f (x+v) := by
    simpa [P, sub_eq_add_neg] using
      integral_neg_eq_self (fun v : E3 => P d z v*f (x+v)) volume
  have hsym : (∫ v : E3, P d z v*symmetricIncrement f x v) =
      2*((∫ v : E3, P d z v*f (x+v))-f x) := by
    calc
      _ = ∫ v : E3, (P d z v*f (x+v)+P d z v*f (x-v))-P d z v*(2*f x) := by
        apply integral_congr_ae; exact Eventually.of_forall (fun v => by unfold symmetricIncrement; ring)
      _ = _ := by
        have hab : Integrable (fun v : E3 => P d z v*f (x+v)+P d z v*f (x-v)) := ha.add hb
        rw [integral_sub hab (hp.mul_const (2*f x)), integral_add ha hb,
          integral_mul_const, he, hn]; ring
  have hscaled : z^(d-3)*sourcedField d f x z = ∫ v : E3, P d z v*f (x+v) := by
    calc
      _ = ∫ y : E3, boundaryPeak d z x y*f y := by
        unfold sourcedField boundaryPeak
        simp_rw [show ∀ y : E3, z^(d-3)*scalarBulkKernel d z x y/kernelMass d * f y =
          (z^(d-3)/kernelMass d)*(scalarBulkKernel d z x y*f y) from fun y => by ring]
        rw [integral_const_mul]; ring
      _ = ∫ v : E3, boundaryPeak d z x (x+v)*f (x+v) :=
        (integral_add_left_eq_self (fun y => boundaryPeak d z x y*f y) x).symm
      _ = _ := by simp_rw [peak_translate d hz]
  have hfac : (∫ v : E3, P d z v*symmetricIncrement f x v) =
      (z^(2*d-3)/kernelMass d)*(∫ v : E3, fractionalDensity d z f x v) := by
    rw [←integral_const_mul]; apply integral_congr_ae
    exact Eventually.of_forall (fun v => by unfold P fractionalDensity; ring)
  rw [hscaled]
  calc
    _ = ((∫ v : E3, P d z v*symmetricIncrement f x v)/2)/z^(2*d-3) := by rw [hsym]; ring
    _ = _ := by rw [hfac]; field_simp [(Real.rpow_pos_of_pos hz (2*d-3)).ne']

theorem fractionalDensity_bound {d : ℝ} (hd : 3/2<d) (x : E3) (f : E3 → ℝ) (z : ℝ) (v : E3) : ‖fractionalDensity d z f x v‖ ≤ ‖fractionalDensity d 0 f x v‖ := by
  by_cases hv : v=0
  · simp [hv, fractionalDensity, symmetricIncrement]; ring_nf; norm_num
  · have hpos : 0<‖v‖ := norm_pos_iff.mpr hv
    simp only [fractionalDensity, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0≤‖v‖^2+z^2) _),
      zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos)
      (le_add_of_nonneg_right (sq_nonneg z)) (by linarith)) (norm_nonneg _)

/-- The normalizable coefficient of the smeared field: the coincidence
singularity is subtracted symmetrically *before* removing the cutoff. -/
theorem fractional_response_of_integrable {d M : ℝ} (hd : 3/2 < d) (x : E3)
    {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y| ≤ M)
    (hi : Integrable (fractionalDensity d 0 f x)) :
    Tendsto (fun z : ℝ => (z^(d-3)*sourcedField d f x z - f x)/z^(2*d-3)) (𝓝[>] 0)
      (𝓝 ((1/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d 0 f x v)) := by
  have hmeas (z : ℝ) : AEStronglyMeasurable (fractionalDensity d z f x) volume := by
    apply Measurable.aestronglyMeasurable
    unfold fractionalDensity symmetricIncrement; fun_prop
  have hlim (v : E3) : Tendsto (fun z : ℝ => fractionalDensity d z f x v) (𝓝[>] 0)
      (𝓝 (fractionalDensity d 0 f x v)) := by
    by_cases hv : v=0
    · simp [hv, fractionalDensity, symmetricIncrement, show f x+f x-2*f x=0 by ring]
    · have hpos : 0<‖v‖ := norm_pos_iff.mpr hv
      have hc : Continuous (fun z : ℝ => (‖v‖^2+z^2)^(-d)*symmetricIncrement f x v) :=
        ((continuous_const.add (continuous_id.pow 2)).rpow_const (fun z => Or.inl
          (show ‖v‖^2+z^2 ≠ 0 by positivity))).mul continuous_const
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure E3)) (l := 𝓝[>] (0:ℝ)) (F := fun z v => fractionalDensity d z f x v)
    (f := fractionalDensity d 0 f x) (fun v => ‖fractionalDensity d 0 f x v‖)
    (Eventually.of_forall hmeas) (Eventually.of_forall (fun z => Eventually.of_forall (fractionalDensity_bound hd x f z)))
    hi.norm (Eventually.of_forall hlim)
  exact (hdc.const_mul (1/(2*kernelMass d))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (fractional_response_identity hd hz x hf hM).symm)

/-- Infrared integrability uses boundedness; ultraviolet integrability uses
the local quadratic cancellation of the symmetric increment. These estimates
give the sharp open interval 3/2<Δ<5/2 for this single subtraction. -/
theorem fractionalDensity_integrable {d C M : ℝ} (hd : 3/2<d) (hd' : d<5/2)
    (x : E3) {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y|≤M)
    (hC : ∀ v : E3, ‖v‖<1 → |symmetricIncrement f x v|≤C*‖v‖^2) :
    Integrable (fractionalDensity d 0 f x) := by
  have hmeas : AEStronglyMeasurable (fractionalDensity d 0 f x) volume := by
    apply Measurable.aestronglyMeasurable; unfold fractionalDensity symmetricIncrement; fun_prop
  have hrank : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hdn : -d ≤ 0 := by linarith
  have hmain (v : E3) : ‖fractionalDensity d 0 f x v‖ = (‖v‖^2)^(-d)*|symmetricIncrement f x v| := by
    simp [fractionalDensity, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  let B := Metric.ball (0:E3) 1
  have hnear : IntegrableOn (fractionalDensity d 0 f x) B := by
    apply integrableOn_ball_of_norm_le_rpow (C := C) (α := 2*d-2) (by rw [hrank]; decide)
      (by rw [hrank]; norm_num; linarith) _ hmeas
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) measurableSet_ball] with v hv
    have hvr : ‖v‖<1 := mem_ball_zero_iff.mp hv
    by_cases hv0 : v=0
    · subst v; simp [hmain, symmetricIncrement, show f x+f x-2*f x=0 by ring,
        Real.zero_rpow (show 2-2*d≠0 by linarith)]
    · have hpos := norm_pos_iff.mpr hv0
      rw [hmain]
      calc
        _ ≤ (‖v‖^2)^(-d)*(C*‖v‖^2) := mul_le_mul_of_nonneg_left (hC v hvr) (Real.rpow_nonneg (sq_nonneg _) _)
        _ = C*((‖v‖^2)^(-d)*‖v‖^2) := by ring
        _ = _ := by rw [←Real.rpow_natCast ‖v‖ 2, ←Real.rpow_mul hpos.le, ←Real.rpow_add hpos]; congr 2; norm_num; ring
  have hglob (v : E3) : |symmetricIncrement f x v|≤4*M := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hM (x+v)); obtain ⟨h3,h4⟩ := abs_le.mp (hM (x-v))
    obtain ⟨h5,h6⟩ := abs_le.mp (hM x)
    exact abs_le.mpr ⟨by unfold symmetricIncrement; linarith, by unfold symmetricIncrement; linarith⟩
  have hfar : IntegrableOn (fractionalDensity d 0 f x) Bᶜ := by
    apply (((kernelShape_integrable hd).const_mul (4*M*2^d)).integrableOn).mono' hmeas.restrict
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) measurableSet_ball.compl] with v hv
    have hvr : 1 ≤ ‖v‖ := le_of_not_gt (fun h => hv (mem_ball_zero_iff.mpr h))
    have hr : 1 ≤ ‖v‖^2 := by nlinarith
    have hlow : (1+‖v‖^2)/2 ≤ ‖v‖^2 := by linarith
    have htail : (‖v‖^2)^(-d) ≤ 2^d*kernelShape d v := by
      calc
        _ ≤ ((1+‖v‖^2)/2)^(-d) := Real.rpow_le_rpow_of_nonpos (by positivity) hlow hdn
        _ = _ := by rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ)≤2), div_inv_eq_mul]; unfold kernelShape; ring
    rw [hmain]
    calc
      _ ≤ (2^d*kernelShape d v)*(4*M) := mul_le_mul htail (hglob v) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      _ = _ := by ring
  rw [←integrableOn_univ, ←union_compl_self B, integrableOn_union]
  exact ⟨hnear,hfar⟩

/-- The classical standard-quantization one-point response at arbitrary x,
including x inside source support, as a fractional-Laplacian-type singular
integral. It is the *normalizable coefficient*; canonical momentum multiplies
it by 2Δ−3 with the inward z-derivative convention. -/
theorem fractional_response {d C M : ℝ} (hd : 3/2<d) (hd' : d<5/2)
    (x : E3) {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y|≤M)
    (hC : ∀ v : E3, ‖v‖<1 → |symmetricIncrement f x v|≤C*‖v‖^2) :
    Tendsto (fun z : ℝ => (z^(d-3)*sourcedField d f x z - f x)/z^(2*d-3)) (𝓝[>] 0)
      (𝓝 ((1/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d 0 f x v)) :=
  fractional_response_of_integrable hd x hf hM (fractionalDensity_integrable hd hd' x hf hM hC)

/-- The conformal mass m²L²=−2 has Δ=2. With U=Φ/z, this is explicitly the
inward derivative (U−f)/z, with the exact 3D half-Laplacian normalization. -/
theorem conformal_half_laplacian {C M : ℝ} (x : E3) {f : E3 → ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y|≤M)
    (hC : ∀ v : E3, ‖v‖<1 → |symmetricIncrement f x v|≤C*‖v‖^2) :
    Tendsto (fun z : ℝ => (sourcedField 2 f x z/z - f x)/z) (𝓝[>] 0)
      (𝓝 ((1/(2*Real.pi^2)) * ∫ v : E3, symmetricIncrement f x v/‖v‖^4)) := by
  have h := fractional_response (d := 2) (by norm_num) (by norm_num) x hf hM hC
  simp only [kernelMass_two] at h
  have hden (v : E3) : fractionalDensity 2 0 f x v = symmetricIncrement f x v/‖v‖^4 := by
    simp [fractionalDensity, Real.rpow_neg (sq_nonneg _), div_eq_mul_inv, mul_comm,
      ← pow_mul]
  simp_rw [hden] at h
  rw [show (2:ℝ)-3=-1 by norm_num, show 2*(2:ℝ)-3=1 by norm_num] at h
  simpa only [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm] using h

/-- Every C² source satisfies the quadratic subtraction bound near each x;
no global boundedness of its Hessian or its derivatives is required. -/
theorem quadratic_increment_of_C2 {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    ∃ C : ℝ, ∀ v : E3, ‖v‖<1 → |symmetricIncrement f x v|≤C*‖v‖^2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc := h1.continuous_fderiv (by decide)
  let B := Metric.closedBall x 1
  obtain ⟨K, hK⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hc.continuousOn
  have hxB : x∈B := Metric.mem_closedBall_self (by norm_num)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hxB)
  have hLip (w : E3) (hw : w ∈ B) : ‖fderiv ℝ f w-fderiv ℝ f x‖ ≤ K*‖w-x‖ :=
    (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => h1.differentiable (by decide) y) hK hxB hw
  have hfirst (w : E3) (hw : ‖w‖<1) : |f (x+w)-f x-fderiv ℝ f x w| ≤ K*‖w‖^2 := by
    let r := ‖w‖
    have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self (norm_nonneg w)
    have hxw : x+w ∈ Metric.closedBall x r := by simp [r, Metric.mem_closedBall, dist_eq_norm]
    have hsmall (y : E3) (hy : y∈Metric.closedBall x r) : ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ K*r := by
      have hy' : ‖y-x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hyB : y ∈ B := by apply Metric.mem_closedBall.mpr; rw [dist_eq_norm]; exact hy'.trans hw.le
      exact (hLip y hyB).trans (mul_le_mul_of_nonneg_left hy' hK0)
    have H := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => hf.differentiable (by decide) y) hsmall hx hxw
    simpa [r, abs_of_nonneg, Real.norm_eq_abs, pow_two, mul_assoc] using H
  refine ⟨2*K, fun v hv => ?_⟩
  have hp := hfirst v hv
  have hm := hfirst (-v) (by simpa using hv)
  rw [norm_neg, map_neg, ←sub_eq_add_neg] at hm
  have he : symmetricIncrement f x v =
    (f (x+v)-f x-fderiv ℝ f x v)+(f (x-v)-f x- (-fderiv ℝ f x v)) := by unfold symmetricIncrement; ring
  rw [he]; exact (abs_add_le ..).trans (by linarith)

/-- Finite signed nonlocal response for all bounded C² sources, including
compactly supported smooth test functions and plane waves. -/
theorem fractional_response_C2 {d M : ℝ} (hd : 3/2<d) (hd' : d<5/2)
    (x : E3) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hM : ∀ y, |f y|≤M) :
    Tendsto (fun z : ℝ => (z^(d-3)*sourcedField d f x z - f x)/z^(2*d-3)) (𝓝[>] 0)
      (𝓝 ((1/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d 0 f x v)) := by
  obtain ⟨C,hC⟩ := quadratic_increment_of_C2 hf x
  exact fractional_response hd hd' x hf.continuous hM hC

/-- The half-Laplacian formula, with the test-source regularity fully discharged. -/
theorem conformal_half_laplacian_C2 {M : ℝ} (x : E3) {f : E3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ y, |f y|≤M) :
    Tendsto (fun z : ℝ => (sourcedField 2 f x z/z - f x)/z) (𝓝[>] 0)
      (𝓝 ((1/(2*Real.pi^2)) * ∫ v : E3, symmetricIncrement f x v/‖v‖^4)) := by
  obtain ⟨C,hC⟩ := quadratic_increment_of_C2 hf x
  exact conformal_half_laplacian x hf.continuous hM hC

#print axioms fractional_response_C2
#print axioms conformal_half_laplacian_C2
end
end AdS4CFT3.Scalar
