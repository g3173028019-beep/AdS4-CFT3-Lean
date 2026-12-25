import AdS4CFT3.HydroSpectralGlobalRNCompositeProfile
import AdS4CFT3.HydroSpectralMatchedGrid

/-!
# Uniform, two-scale Euclidean hydrodynamics for the actual holographic response

The error in the composite stress-charge profile tends to zero uniformly
over the entire nonnegative Euclidean frequency axis at fixed small
momentum. This is an absolute estimate, not a uniform relative-error
claim for a response which vanishes at high frequency. Pointwise asymptotic
expansions in the acoustic and heat variables alone would not imply this:
positivity and monotonicity of the exact RN Stieltjes spectrum prevent
weight or an uncontrolled intermediate band from escaping both scales.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem euclidean_zero_value {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (u v : Source) :
    euclidean ha ν u v q 0=(boundary ha ν u v q 0).re := by
  unfold euclidean; rw [Complex.ofReal_zero,causal_static_real ap ha qn,Complex.ofReal_re]

theorem below_static {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (v : Source) (nz : v≠0) : euclidean ha ν v v q x≤euclidean ha ν v v q 0 := by
  have I:Integrable (staticSpectrum ha ν v v q) := (physical_dispersion ap ha qn vn v v).1
  have J:=(positive_frequency_formula ap ha qn vn xp v v).1
  have sum:=integral_mono_ae J I (by
    filter_upwards [spectral_strict_ae ap ha qn vn v nz] with ω h
    exact mul_le_of_le_one_left h.le (screen_bounds xp ω).2.le)
  rw [response_integral ap ha qn vn xp] at sum
  change _≤∫ω:ℝ,(boundary ha ν v v q ω).im/ω at sum
  rw [(physical_dispersion ap ha qn vn v v).2] at sum
  rw [euclidean_zero_value ap ha qn]
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp sum

theorem physical_antitone {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (v : Source) : AntitoneOn (euclidean ha ν v v q) (Ici 0) := by
  intro x hx y hy h
  by_cases z:v=0
  · simp [z,euclidean,physical,causal,Optical.vertex]
  rcases h.eq_or_lt with e|lt
  · rw [e]
  have x0 : 0≤x := hx
  rcases x0.eq_or_lt with e|xp
  · subst x; exact below_static ap ha qn vn lt v z
  · exact (strict_frequency_order ap ha qn vn xp lt v z).le

theorem physical_range {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0≤x) (v : Source) : euclidean ha ν v v q x∈Icc 0 ((boundary ha ν v v q 0).re) := by
  rw [←euclidean_zero_value ap ha qn]
  refine ⟨?_,physical_antitone ap ha qn vn v (by simp : (0:ℝ)∈Ici 0) xp xp⟩
  rcases xp.eq_or_lt with e|h
  · subst x
    by_cases z:v=0
    · simp [z,euclidean,physical,causal,Optical.vertex]
    · rw [euclidean_zero_value ap ha qn]; exact (static_strict ap ha qn vn v z).le
  · exact euclidean_nonnegative ap ha qn vn h v

theorem calibrated_profile {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    {t : ℝ} (tp : 0<t) (lt : t<covariance a ν v v) (off : t≠acousticPlateau a ν v v) :
    ∃y:ℕ → ℝ,(∀n,0≤y n) ∧
      Tendsto (fun n=>euclidean ha ν v v (q n) (y n)) atTop (𝓝 t) ∧
      Tendsto (fun n=>composite a ν v v (q n) (y n)) atTop (𝓝 t) := by
  have qr:Tendsto q atTop (𝓝[>](0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨qz,Eventually.of_forall qp⟩
  rcases lt_or_gt_of_ne off with low|high
  · obtain ⟨σ,sp,h⟩:=sound_level tp low
    have e:acousticCrossover a ν σ v v=t := (acousticLaw_eq ..).trans h
    rw [←e]
    exact ⟨fun n=>q n*σ,fun n=>mul_nonneg (qp n).le sp.le,
      (propagating_euclidean_ray ap ha vn sp v v).comp qr,composite_sound_ray v v sp qp qz⟩
  · rw [←trapezoid_static] at lt
    obtain ⟨σ,sp,h⟩:=heat_level (RN.diff_width_pos ap) high lt
    have e:heatCrossover a ν σ v v=t := (thermalLaw_eq ..).trans h
    rw [←e]
    exact ⟨fun n=>q n^2*σ,fun n=>mul_nonneg (sq_nonneg _) sp.le,
      (diffusive_euclidean_ray ap ha vn sp.le v v).comp qr,composite_heat_ray v v σ qp qz⟩

theorem diagonal_composite_error {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) {x : ℕ → ℝ} (xp : ∀n,0≤x n) :
    Tendsto (fun n=>euclidean ha ν v v (q n) (x n)-composite a ν v v (q n) (x n)) atTop (𝓝 0) := by
  apply MatchedGrid.calibrations_match (P:=acousticPlateau a ν v v) (M:=covariance a ν v v)
      (A:=fun n=>(boundary ha ν v v (q n) 0).re) _ _ _ _ (zero_frequency_longwave ap ha vn v v qp qz) _ x xp
  · intro n; exact physical_antitone ap ha (qp n).ne' vn v
  · intro n; exact composite_antitone ap (qp n) v
  · intro n w wp; exact physical_range ap ha (qp n).ne' vn wp v
  · intro n w wp; exact composite_range ap (qp n) wp v
  · intro t p h e; exact calibrated_profile ap ha vn v qp qz p h e

theorem euclidean_all_pairing {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q x : ℝ) :
    euclidean ha ν (u+v) (u+v) q x-euclidean ha ν (u-v) (u-v) q x=4*euclidean ha ν u v q x := by
  unfold euclidean physical causal
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold Optical.vertex; dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

theorem composite_pairing (a ν : ℝ) (u v : Source) (q x : ℝ) :
    composite a ν (u+v) (u+v) q x-composite a ν (u-v) (u-v) q x=4*composite a ν u v q x := by
  unfold composite soundLaw heatLaw acousticPlateau centralVertex acousticCharge
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

/-- The frequency sequence is completely arbitrary, may approach zero
on either microscopic scale or between them, or diverge. -/
theorem mixed_composite_error {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) {x : ℕ → ℝ} (xp : ∀n,0≤x n) :
    Tendsto (fun n=>euclidean ha ν u v (q n) (x n)-composite a ν u v (q n) (x n)) atTop (𝓝 0) := by
  have L:=((diagonal_composite_error ap ha vn (u+v) qp qz xp).sub
    (diagonal_composite_error ap ha vn (u-v) qp qz xp)).div_const 4
  rw [sub_zero,zero_div] at L; apply L.congr; intro n
  linear_combination (norm:=ring) (euclidean_all_pairing ha ν u v (q n) (x n)-composite_pairing a ν u v (q n) (x n))/4

/-- Full supremum-in-frequency interpretation, with no frequency cutoff,
assumed smooth remainders, or smallness condition on x/q². -/
theorem uniform_euclidean_profile {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source) :
    ∀ε>0,∃δ>0,∀q:ℝ,0<q→q<δ→∀x:ℝ,0≤x→ |euclidean ha ν u v q x-composite a ν u v q x|<ε := by
  intro ε ep; by_contra! h
  let r:=fun n:ℕ=>1/((n:ℝ)+1)
  have rp:∀n,0<r n := by intro n; unfold r; positivity
  choose q qp qr x xp bad using fun n=>h (r n) (rp n)
  have qt:Tendsto q atTop (𝓝 0) := squeeze_zero (fun n=>(qp n).le) (fun n=>(qr n).le)
    (show Tendsto r atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  have T:=(mixed_composite_error ap ha vn u v qp qt xp).norm
  rw [norm_zero] at T
  obtain ⟨n,small⟩:=(T.eventually_lt_const ep).exists
  exact (not_lt_of_ge (bad n)) small

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
