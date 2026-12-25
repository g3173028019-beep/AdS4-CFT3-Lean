import AdS4CFT3.HydroElectricRNAllMomentumCrossing
import AdS4CFT3.HydroElectricRNEuclideanCoefficients

/-!
# A physical finite-bias Euclidean screening measurement

Integrability is inherited from the single-state renormalized density,
not from a rule that interchanges two conditionally convergent integrals.
Different reservoirs are scaled to the same laboratory momentum and
screen energy before taking their difference.
-/
noncomputable section
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

theorem lorentz_dilation {r : ℝ} (rp : 0<r) {x : ℝ} (xp : 0<x) (ω : ℝ) :
    wideWindow x ω=wideWindow (x/r) (ω/r) := by
  have h:ω^2+x^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos xp)).ne'
  have j:(ω/r)^2+(x/r)^2≠0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (div_pos xp rp))).ne'
  unfold wideWindow; field_simp [rp.ne',h,j]

theorem bounded_screen_times {D : ℝ → ℝ} (I : Integrable D) {x : ℝ} (xp : 0<x) :
    Integrable (fun ω:ℝ=>wideWindow x ω*D ω) :=
  I.bdd_mul (window_continuous xp).aestronglyMeasurable (c:=1) (ae_of_all _ (window_unit_bound xp))

def dimensionalEuclidean {Q : ℝ} (hot : Q^2<3) (r K : ℝ) (u v : Source) (x : ℝ) :=
  (dimensionalCausal hot r K u v (x:ℂ)).re

/-- A single equilibrium: the window integrates the continuum-subtracted
physical absorption, retaining its explicit linear divergence term. -/
theorem dimensional_screen {Q r K x : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (kn : K≠0) (xp : 0<x) (u v : Source) :
    (∫ω:ℝ,wideWindow x ω*dimensionalRemainder hot r K u v ω)=Real.pi*
      (x^2*dimensionalEuclidean hot r K u v x-x*physicalContinuum (RN.horizonTemp Q r) K u v) := by
  let T:=RN.horizonTemp Q r; let ν:=electricUnit Q r; let U:=uvMatrix (Q^2) ((K/r)^2) ν (forceSource u) (forceSource v)
  let D:=absorptionRemainder hot ν (forceSource u) (forceSource v) (K/r)
  let L:=fun z:ℝ=>wideWindow (x/r) z*D z
  have eq: (fun ω:ℝ=>wideWindow x ω*dimensionalRemainder hot r K u v ω)=fun ω:ℝ=>r^2*T*L (r⁻¹*ω) := by
    funext ω; rw [remainder_units qp rp,lorentz_dilation rp xp,show ω/r=r⁻¹*ω by ring]; unfold L D T ν; ring
  rw [eq,integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos rp,smul_eq_mul]
  change r^2*T*(r*(∫y:ℝ,wideWindow (x/r) y*D y))=_
  have H:=measured_first_moment (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne') (unit_positive qp rp).ne'
    (div_pos xp rp) (forceSource u) (forceSource v)
  change (∫y:ℝ,wideWindow (x/r) y*D y)=Real.pi*((x/r)^2*euclidean hot ν (forceSource u) (forceSource v) (K/r) (x/r)-x/r*U) at H
  rw [H,←continuum_units qp rp]
  unfold dimensionalEuclidean dimensionalCausal GlobalRN.euclidean
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_div]
  unfold U T ν; field_simp [rp.ne']

def forceEuclidean (β α K : ℝ) (u v : Source) (x : ℝ) :=
  dimensionalEuclidean (admissible_chart α) (chartRadius β α) K u v x

/-- Raw finite difference: the linear subtraction has canceled exactly. -/
theorem finite_bias_screen {β α b K x : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b)
    (kn : K≠0) (xp : 0<x) (u v : Source) :
    (∫ω:ℝ,wideWindow x ω*difference β α b K u v ω)=
      Real.pi*x^2*(forceEuclidean β b K u v x-forceEuclidean β α K u v x) := by
  let D:=fun h:ℝ=>dimensionalRemainder (admissible_chart h) (chartRadius β h) K u v
  have eq (ω:ℝ):difference β α b K u v ω=D b ω-D α ω := by
    unfold difference D dimensionalRemainder forceSpectrum; rw [chart_temperature bp,chart_temperature bp]; ring
  have one {h:ℝ} (ph:0<h):Integrable (fun ω:ℝ=>wideWindow x ω*D h ω) :=
    bounded_screen_times (dimensional_sum (charge_positive ph) (div_pos (radius_positive _) bp) (admissible_chart h) kn u v).1 xp
  have ax {h:ℝ} (ph:0<h) : (∫ω:ℝ,wideWindow x ω*D h ω)=
      Real.pi*(x^2*forceEuclidean β h K u v x-x*physicalContinuum (1/β) K u v) := by
    have t:=dimensional_screen (r:=chartRadius β h) (charge_positive ph) (div_pos (radius_positive h) bp) (admissible_chart h) kn xp u v
    rw [chart_temperature bp h] at t; exact t
  simp_rw [eq,mul_sub]; rw [integral_sub (one bt) (one ap),ax bt,ax ap]; ring

/-- Euclidean form of the full fifth-order force expansion on x→∞. -/
theorem force_euclidean_fifth {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    let Y:=dimensionalCausal (admissible_chart α) (chartRadius β α) K u v
    Tendsto (fun x:ℝ=>(Y (x:ℂ)-dimensionfulMatrixJet (1/β) (RN.pressure (chartCharge α) (chartRadius β α))
      (stateDensity β α) K u v ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5) atTop (𝓝 0) := by
  let s:=fun x:ℝ=>((max 0 x:ℝ):ℂ)
  have hs:∀x,0≤(s x).re := fun x=>le_max_left ..
  have lg:Tendsto (fun x=>‖s x‖) atTop atTop := tendsto_id.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x h; simp [s,max_eq_right h.le,abs_of_pos h])
  have E:=physical_expansion (r:=chartRadius β α) (charge_positive ap) (div_pos (radius_positive α) bp) (admissible_chart α) kn u v hs lg
  rw [chart_temperature bp] at E; apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p; simp [s,max_eq_right p.le,stateDensity]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
