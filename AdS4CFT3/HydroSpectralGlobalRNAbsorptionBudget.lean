import AdS4CFT3.HydroSpectralGlobalRNThirdRemainder
import AdS4CFT3.HydroSpectralGlobalRNEuclideanPositive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First ultraviolet-subtracted absorption sum rule for physical RN sources

The subtraction is the actual continuum level U, not an adjustable
counterterm: R(ω)=ω Imχ(ω)−U. We prove R is absolutely integrable from
the third-order bulk bound, including local control at zero. The
Euclidean resolvent then measures progressively wider frequency windows,
with an exactly integrated subtraction. The result is π times the
*computed* second bulk coefficient. In particular the stress-electric
moment is an ordinary unsubtracted integral with a definite sign.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

/-- A compact-band measurement and a two-sided inverse-square envelope
give an ordinary integral on the line, with no principal value. -/
theorem integrable_by_quadratic_tail {f : ℝ → ℝ} (meas : AEStronglyMeasurable f volume)
    (localI : ∀r:ℝ,IntegrableOn f (Ioo (-r) r)) {C R : ℝ} (c : 0≤C)
    (bound : ∀ω:ℝ,R≤|ω| → ω^2*‖f ω‖≤C) : Integrable f := by
  let b:=max 1 R
  let K:=Ioo (-b) b
  have km : MeasurableSet K := measurableSet_Ioo
  rw [←integrableOn_univ,←union_compl_self K,integrableOn_union]
  refine ⟨localI b,?_⟩
  have G:= (integrable_inv_one_add_sq.const_mul (2*C)).integrableOn (s:=Kᶜ)
  apply G.mono' meas.restrict
  filter_upwards [ae_restrict_mem (μ:=volume) km.compl] with x hx
  have out : b≤|x| := by
    by_contra! n; exact hx ((abs_lt.mp n): x∈K)
  have one:1≤|x| := (le_max_left ..).trans out
  have sq:1≤x^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) one,sq_abs x]
  have cap:=bound x ((le_max_right ..).trans out)
  change ‖f x‖≤2*C*(1+x^2)⁻¹
  rw [←div_eq_mul_inv]; apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [cap,mul_le_mul_of_nonneg_right sq (norm_nonneg (f x))]

theorem renormalized_density {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :
    absorptionRemainder ha ν u v q ω=ω^2*staticSpectrum ha ν u v q ω-uvMatrix a (q^2) ν u v := by
  unfold absorptionRemainder staticSpectrum
  by_cases n:ω=0
  · simp [n]
  · field_simp [n]

theorem absolute_first_moment {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) : Integrable (absorptionRemainder ha ν u v q) := by
  let S:=staticSpectrum ha ν u v q
  let U:=uvMatrix a (q^2) ν u v
  have I:Integrable S := (physical_dispersion ap ha qn vn u v).1
  have eq:absorptionRemainder ha ν u v q=fun ω:ℝ=>ω^2*S ω-U :=
    funext (renormalized_density ha ν u v q)
  obtain ⟨C,c,R,bd⟩:=absorption_remainder_bound ap ha qn vn u v
  apply integrable_by_quadratic_tail _ _ c bd
  · rw [eq]; exact (((continuous_id.pow 2).aestronglyMeasurable).mul I.aestronglyMeasurable).sub aestronglyMeasurable_const
  · intro r
    rw [eq]
    have W:=IntegrableOn.continuousOn_mul (g:=fun x:ℝ=>x^2) (g':=S) (continuous_id.pow 2).continuousOn
      (I.integrableOn (s:=Icc (-r) r)) isCompact_Icc
    have A : IntegrableOn (fun _:ℝ=>U) (Icc (-r) r) := continuous_const.continuousOn.integrableOn_Icc
    exact (W.sub A).mono_set Ioo_subset_Icc_self

def wideWindow (x ω : ℝ) := x^2/(ω^2+x^2)

theorem normalized_window {x : ℝ} (p : 0<x) (ω : ℝ) :
    wideWindow x ω=(1+(x⁻¹*ω)^2)⁻¹ := by
  have n:= (add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos p)).ne'
  have h:(1+(x⁻¹*ω)^2)≠0 := by positivity
  unfold wideWindow; field_simp [p.ne',n,h]; ring

theorem window_budget {x : ℝ} (p : 0<x) :
    Integrable (wideWindow x) ∧ (∫ω:ℝ,wideWindow x ω)=Real.pi*x := by
  simp_rw [show wideWindow x=(fun ω:ℝ=>(1+(x⁻¹*ω)^2)⁻¹) from funext (normalized_window p)]
  refine ⟨integrable_inv_one_add_mul_sq (inv_ne_zero p.ne'),?_⟩
  rw [integral_univ_inv_one_add_mul_sq,abs_inv,abs_of_pos p,div_inv_eq_mul]

theorem window_unit_bound {x : ℝ} (p : 0<x) (ω : ℝ) : ‖wideWindow x ω‖≤1 := by
  rw [normalized_window p,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem window_continuous {x : ℝ} (p : 0<x) : Continuous (wideWindow x) :=
  continuous_const.div ((continuous_id.pow 2).add continuous_const)
      (fun ω=>(add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos p)).ne')

theorem window_limit (ω : ℝ) : Tendsto (fun x:ℝ=>wideWindow x ω) atTop (𝓝 1) := by
  have t:=(((tendsto_inv_atTop_zero.mul_const ω).pow 2).const_add (1:ℝ))
  simp only [zero_mul,zero_pow (by decide : 2≠0),add_zero] at t
  have h:=t.inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  exact (normalized_window p ω).symm

/-- Widening the Lorentzian window in any L¹ signed spectrum recovers
its full ordinary integral, not just a subsequential value. -/
theorem windows_exhaust {D : ℝ → ℝ} (I : Integrable D) :
    Tendsto (fun x:ℝ=>∫ω:ℝ,wideWindow x ω*D ω) atTop (𝓝 (∫ω:ℝ,D ω)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ω:ℝ=>‖D ω‖)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
    exact (window_continuous p).aestronglyMeasurable.mul I.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
    apply ae_of_all; intro ω; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (window_unit_bound p ω)
  · exact I.norm
  · apply ae_of_all; intro ω; simpa only [one_mul] using (window_limit ω).mul_const (D ω)

theorem measured_first_moment {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (xp : 0<x) (u v : Source) :
    (∫ω:ℝ,wideWindow x ω*absorptionRemainder ha ν u v q ω)=
      Real.pi*(x^2*euclidean ha ν u v q x-x*uvMatrix a (q^2) ν u v) := by
  let S:=staticSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  have D (ω:ℝ) : wideWindow x ω*absorptionRemainder ha ν u v q ω=
      x^2*(screen x ω*S ω)-U*wideWindow x ω := by
    rw [renormalized_density]; unfold wideWindow screen S U; ring
  simp_rw [D]
  have b:Integrable (fun ω:ℝ=>x^2*(screen x ω*S ω)) :=
    ((positive_frequency_formula ap ha qn vn xp u v).1).const_mul (x^2)
  rw [integral_sub b ((window_budget xp).1.const_mul U),integral_const_mul,integral_const_mul,
    (window_budget xp).2,response_integral ap ha qn vn xp]; ring

/-- The RN first spectral moment after subtraction of the measured UV
level; no adjustable contact or residual convergence hypothesis. -/
theorem first_absorption_sum {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) :
    Integrable (absorptionRemainder ha ν u v q) ∧
    (∫ω:ℝ,absorptionRemainder ha ν u v q ω)=Real.pi*secondMatrix a (q^2) ν u v := by
  have I:=absolute_first_moment ap ha qn vn u v
  refine ⟨I,?_⟩
  have L:=(windows_exhaust I).congr' ((eventually_gt_atTop (0:ℝ)).mono fun x p=>
    measured_first_moment ap ha qn vn p u v)
  let s:=fun x:ℝ=>((max 0 x:ℝ):ℂ)
  have p:∀x,0≤(s x).re := fun x=>le_max_left .. 
  have t:Tendsto (fun x=>‖s x‖) atTop atTop := tendsto_id.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
    simp [s,max_eq_right h.le,abs_of_pos h])
  have V:=Complex.continuous_re.continuousAt.tendsto.comp (causal_second_coefficient ap ha qn vn u v p t)
  rw [Complex.ofReal_re] at V
  apply tendsto_nhds_unique L
  apply (V.const_mul Real.pi).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  simp only [Function.comp_apply,s,max_eq_right h.le,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,euclidean]
  ring

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
