import AdS4CFT3.HydroElectricRNScreenedContrasts
import AdS4CFT3.HydroElectricRNTwoMomentCrossing

/-!
# Exact finite-momentum second moment and double crossings of pure current

One more convergent integral of actual finite-bias absorption is
available because its two leading UV terms cancel. The positive
Euclidean screened measurement fixes its value. In particular the two
independent zeros of the *integrated* electric contrast force at least
two distinct positive real-frequency crossings of the actual spectrum.
-/
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

/-- Convergence of the weighted density, not merely existence of a
windowed limit or a distributional moment. -/
theorem finite_bias_second_integrable {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b)
    (kn : K≠0) (u v : Source) : Integrable (fun ω:ℝ=>ω^2*difference β α b K u v ω) := by
  let F:=difference β α b K u v
  let c:=((stateDensity β b)^2-(stateDensity β α)^2)/4*physicalContinuum (1/β) K u v
  have h:Tendsto (fun x:ℝ=>x^4*F x) atTop (𝓝 c) := ultraviolet_bias_coefficient bp ap bt kn u v
  obtain ⟨r,R⟩:=eventually_atTop.mp ((tendsto_order.mp h.norm).2 (‖c‖+1) (lt_add_one _))
  have fc:Continuous (fun x:ℝ=>x^2*F x) := (continuous_id.pow 2).mul (continuous_difference bp ap bt kn u v)
  apply integrable_by_quadratic_tail fc.aestronglyMeasurable
    (fun r=>fc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (C:=‖c‖+1) (R:=r) (by positivity)
  intro ω hω
  have p:=R |ω| hω
  have e:F |ω|=F ω := by
    rcases le_total 0 ω with n|n
    · rw [abs_of_nonneg n]
    · rw [abs_of_nonpos n]; exact difference_even ..
  rw [e,norm_mul,Real.norm_of_nonneg (by positivity : 0≤|ω|^4)] at p
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ω)]
  calc ω^2*(ω^2*‖F ω‖) = |ω|^4*‖F ω‖ := by rw [show |ω|^4=(|ω|^2)^2 by ring,sq_abs]; ring
       _≤_ := p.le

/-- The second moment appears as a convergent screening remainder.
The formula is exact at each finite positive screen energy. -/
theorem second_window_identity {F : ℝ→ℝ} (I : Integrable F) {x : ℝ} (xp : 0<x) :
    (∫ω:ℝ,wideWindow x ω*(ω^2*F ω))=x^2*((∫ω:ℝ,F ω)-(∫ω:ℝ,wideWindow x ω*F ω)) := by
  have e (ω:ℝ) : wideWindow x ω*(ω^2*F ω)=x^2*(F ω-wideWindow x ω*F ω) := by
    unfold wideWindow; field_simp [(add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos xp)).ne']; ring
  simp_rw [e]; rw [integral_const_mul,integral_sub I (bounded_screen_times I xp)]

/-- Full matrix signed area: the second spectral moment is exactly
3K²/4 times the first. Neither side is a principal value. -/
theorem finite_bias_second_sum {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b)
    (kn : K≠0) (u v : Source) :
    (∫ω:ℝ,ω^2*difference β α b K u v ω)=3*K^2/4*(∫ω:ℝ,difference β α b K u v ω) := by
  let F:=difference β α b K u v
  let V:=fun h:ℝ=>physicalSubleading (1/β) (RN.pressure (chartCharge h) (chartRadius β h)) (stateDensity β h) K u v
  have mass:(∫ω:ℝ,F ω)=Real.pi*(V b-V α) := by
    obtain ⟨I,H⟩:=difference_sum bp ap bt kn u v
    rw [H]; unfold V physicalSubleading stateDensity; rw [chart_pressure bp,chart_pressure bp,force_density bp,force_density bp]
    unfold charge1; ring
  have ed:=Transfer.euclidean_second_moment (force_euclidean_fifth bp ap kn u v) (force_euclidean_fifth bp bt kn u v)
  change Tendsto (fun x:ℝ=>x^2*(V b-V α-x^2*(forceEuclidean β b K u v x-forceEuclidean β α K u v x))) atTop
    (𝓝 (3*K^2*(V b-V α)/4)) at ed
  have rc:=ed.const_mul Real.pi
  have W:=windows_exhaust (finite_bias_second_integrable bp ap bt kn u v)
  change (∫x:ℝ,x^2*F x)=3*K^2/4*(∫x:ℝ,F x)
  apply tendsto_nhds_unique W
  rw [mass,show 3*K^2/4*(Real.pi*(V b-V α))=Real.pi*(3*K^2*(V b-V α)/4) by ring]
  apply rc.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  rw [second_window_identity (difference_sum bp ap bt kn u v).1 xp,show (∫ω:ℝ,difference β α b K u v ω)=_ from mass,
    finite_bias_screen bp ap bt kn xp u v]; ring

/-- In particular: positive gain, exact crossing, negative loss,
second exact crossing, and renewed gain in increasing frequency order. -/
theorem pure_current_two_crossings {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Moment.Alternation (difference β α b K electricSource electricSource) := by
  obtain ⟨I,Z⟩:=current_redistribution bp ap (ap.trans lt) kn
  have E:=finite_bias_second_sum bp ap (ap.trans lt) kn electricSource electricSource
  rw [Z,mul_zero] at E
  have n:electricSource≠0 := by intro e; have d:=congrArg Prod.snd e; norm_num [electricSource] at d
  obtain ⟨Ω,p,H⟩:=high_frequency_gain bp ap lt kn n
  exact Moment.two_moment_alternation (continuous_difference bp ap (ap.trans lt) kn ..) (difference_even β α b K electricSource electricSource)
    (by simp [difference]) I (finite_bias_second_integrable bp ap (ap.trans lt) kn ..) Z E p H

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
