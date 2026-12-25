import AdS4CFT3.HydroSpectralGlobalRNShortTime
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Relaxation at fixed momentum is not uniform at zero momentum

Every finite-momentum Kubo signal decays to zero at late times by its
actual continuous spectral measure. In contrast, taking long wavelength
first leaves the nonzero thermodynamic covariance at each fixed time.
Thus the limiting conserved energy/current fluctuation is not a
nondecaying pole inserted at any nonzero wave number.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
open Real Complex Set Filter MeasureTheory
open scoped Topology Real FourierTransform
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem cosine_dephasing {F : ℝ → ℝ} (I : Integrable F) :
    Tendsto (cosineProbe F) atTop (𝓝 0) := by
  let z:=fun ω:ℝ=>(F ω:ℂ)
  let A:=fun w:ℝ=>∫ω:ℝ,𝐞 (-(ω*w)) • z ω
  have t:Tendsto A atTop (𝓝 0) := (Real.tendsto_integral_exp_smul_cocompact z).mono_left atTop_le_cocompact
  have b:Tendsto (fun t:ℝ=>t/(2*Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (mul_pos (by norm_num) Real.pi_pos)
  have S:=Complex.continuous_re.continuousAt.tendsto.comp (t.comp b)
  rw [Complex.zero_re] at S; apply S.congr; intro t
  let w:=t/(2*Real.pi)
  let H:=fun ω:ℝ=>𝐞 (-(ω*w)) • z ω
  have J:Integrable H := by
    simpa only [Real.inner_apply,mul_comm] using (Real.fourierIntegral_convergent_iff w).2
      (show Integrable z from I.ofReal)
  change RCLike.re (∫ω:ℝ,H ω)=∫ω:ℝ,Real.cos (t*ω)*F ω
  rw [←integral_re J]; apply integral_congr_ae; apply ae_of_all; intro ω
  change (𝐞 (-(ω*w)) • (F ω:ℂ)).re=Real.cos (t*ω)*F ω
  rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re,
    Complex.I_re,Complex.I_im,Complex.mul_im,mul_one,add_zero,Real.exp_zero,one_mul]
  have e:2*Real.pi* -(ω*w)= -(t*ω) := by unfold w; field_simp [Real.pi_ne_zero]
  rw [e,Real.cos_neg]

/-- Decay holds entry by entry, including signed mixed correlations,
without a positivity assumption on the detector pair. -/
theorem fixed_momentum_late_time {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) : Tendsto (kernelTime ha ν u v q) atTop (𝓝 0) :=
  cosine_dephasing (physical_dispersion ap ha qn vn u v).1

theorem fixed_time_longwave {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n=>kernelTime ha ν u v (q n) t) atTop (𝓝 (Real.pi*covariance a ν u v)) := by
  let φ:=fun ω:ℝ=>Real.cos (t*ω)
  have C:Continuous φ := by unfold φ; fun_prop
  have h:=mixed_weak ap ha vn u v qp qz C.aestronglyMeasurable C.continuousAt
    (by norm_num : (0:ℝ)≤1) (fun ω=>Real.abs_cos_le_one (t*ω))
  simpa only [φ,mul_zero,Real.cos_zero,one_mul,kernelTime,cosineProbe] using h

/-- Ordered limits differ on every nonzero diagonal channel. The
inequality between the two numerical limits is a strict theorem, not
merely lack of an interchange-of-limits justification. -/
theorem relaxation_limits_disagree {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (v : Source) (nz : v≠0) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    (∀n,Tendsto (kernelTime ha ν v v (q n)) atTop (𝓝 0)) ∧
    (∀t,Tendsto (fun n=>kernelTime ha ν v v (q n) t) atTop (𝓝 (Real.pi*covariance a ν v v))) ∧
    0<Real.pi*covariance a ν v v :=
  ⟨fun n=>fixed_momentum_late_time ap ha vn (qp n).ne' v v,
    fixed_time_longwave ap ha vn v v qp qz,mul_pos Real.pi_pos (positive_definite ap ha vn v nz)⟩

/-- No uniform late-time decay threshold works for all sufficiently
small momenta. Every late time and every momentum cutoff contain a
detector still retaining more than half its equilibrium covariance. -/
theorem no_uniform_dephasing {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (v : Source)
    (nz : v≠0) (t : ℝ) {Q : ℝ} (Qp : 0<Q) :
    ∃q:ℝ,0<q ∧ q<Q ∧ Real.pi*covariance a ν v v/2<kernelTime ha ν v v q t := by
  let q:=fun n:ℕ=>1/((n:ℝ)+1)
  have qp:∀n,0<q n := by intro n; unfold q; positivity
  have qz:Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tr:=fixed_time_longwave ap ha vn v v qp qz t
  have p:=mul_pos Real.pi_pos (positive_definite ap ha vn v nz)
  obtain ⟨n,lo,hi⟩:=((qz.eventually_lt_const Qp).and (tr.eventually_const_lt (half_lt_self p))).exists
  exact ⟨q n,qp n,lo,hi⟩

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
