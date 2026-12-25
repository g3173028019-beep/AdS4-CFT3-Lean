import AdS4CFT3.HydroElectricRNFourthSpectralIntegrability

/-!
# Renormalized fourth spectral sum of a charged RN state pair

The quartic spectral moment is not an ordinary moment of the raw
density. Subtraction of its unique constant ultraviolet tail makes it
integrable, and its integral then equals π times the difference of
the sixth dispersive response coefficients. In JJ this reads pressure
using a purely absorptive integral over the whole real-frequency line.
-/
noncomputable section
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

theorem fourth_screen_identity {F : ℝ→ℝ} (i : Integrable F) (j : Integrable (fun w:ℝ=>w^2*F w))
    {x : ℝ} (xp : 0<x) (C : ℝ) :
    (∫w:ℝ,wideWindow x w*(w^4*F w-C))=x^2*(∫w:ℝ,w^2*F w)-x^4*(∫w:ℝ,F w)+
      x^4*(∫w:ℝ,wideWindow x w*F w)-C*(Real.pi*x) := by
  have A:=j.const_mul (x^2);have B:=i.const_mul (x^4);have D:=(bounded_screen_times i xp).const_mul (x^4)
  have E:=(window_budget xp).1.const_mul C
  have w (ω:ℝ):wideWindow x ω*(ω^4*F ω-C)=(x^2*(ω^2*F ω)-x^4*F ω)+x^4*(wideWindow x ω*F ω)-C*wideWindow x ω := by
    unfold wideWindow;field_simp [(add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos xp)).ne'];ring
  have AB:Integrable (fun y:ℝ=>x^2*(y^2*F y)-x^4*F y) := A.sub B
  have ABD:Integrable (fun y:ℝ=>x^2*(y^2*F y)-x^4*F y+x^4*(wideWindow x y*F y)) := AB.add D
  simp_rw [w];rw [integral_sub ABD E,integral_add AB D,integral_sub A B,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,(window_budget xp).2]

theorem force_euclidean_sixth {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    let P:=RN.pressure (chartCharge α) (chartRadius β α);let n:=stateDensity β α
    let Y:=dimensionalCausal (admissible_chart α) (chartRadius β α) K u v
    Tendsto (fun x:ℝ=>(Y (x:ℂ)-dimensionfulMatrixJet (1/β) P n K u v ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^6)
      atTop (𝓝 ((dimensionfulSixth (1/β) P n K u v:ℝ):ℂ)) := by
  let s:=fun x:ℝ=>((max 0 x:ℝ):ℂ)
  have hs:∀x,0≤(s x).re := fun x=>le_max_left ..
  have lg:Tendsto (fun x=>‖s x‖) atTop atTop := tendsto_id.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x p;simp [s,max_eq_right p.le,abs_of_pos p])
  have E:=physical_sixth_expansion (r:=chartRadius β α) (charge_positive ap) (div_pos (radius_positive α) bp) (admissible_chart α) kn u v hs lg
  rw [chart_temperature bp] at E;apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p;simp [s,max_eq_right p.le,stateDensity]

def forceSixth (β α K : ℝ) (u v : Source) :=
  dimensionfulSixth (1/β) (RN.pressure (chartCharge α) (chartRadius β α)) (stateDensity β α) K u v

theorem renormalized_fourth_sum {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) (u v : Source) :
    (∫w:ℝ,subtractedFourth β α b K u v w)=Real.pi*(forceSixth β b K u v-forceSixth β α K u v) := by
  let F:=difference β α b K u v;let U:=physicalContinuum (1/β) K u v
  let V:=fun h:ℝ=>physicalSubleading (1/β) (RN.pressure (chartCharge h) (chartRadius β h)) (stateDensity β h) K u v
  let c:=fourthSubtraction β α b K u v;let W:=fun h:ℝ=>forceSixth β h K u v
  let E:=fun h:ℝ=>3*K^4/8+(stateDensity β h)^2/4
  have mass:(∫w:ℝ,F w)=Real.pi*(V b-V α) := by
    rw [(difference_sum bp ap bt kn u v).2];unfold V physicalSubleading stateDensity
    rw [chart_pressure bp,chart_pressure bp,force_density bp,force_density bp];unfold charge1;ring
  have p: (E b-E α)*U=c := by unfold E U c fourthSubtraction;ring
  have H:=Transfer.euclidean_fourth_subtracted (force_euclidean_sixth bp ap kn u v) (force_euclidean_sixth bp bt kn u v)
  change Tendsto (fun x:ℝ=>x^2*(3*K^2*(V b-V α)/4)-x^4*(V b-V α)+
    x^6*(forceEuclidean β b K u v x-forceEuclidean β α K u v x)-x*((E b-E α)*U)) atTop (𝓝 (W b-W α)) at H
  rw [p] at H
  apply tendsto_nhds_unique (windows_exhaust (fourth_integrable bp ap bt kn u v))
  apply (H.const_mul Real.pi).congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  change _=(∫w:ℝ,wideWindow x w*(w^4*F w-c))
  rw [fourth_screen_identity (difference_sum bp ap bt kn u v).1 (finite_bias_second_integrable bp ap bt kn u v) xp c,
    finite_bias_second_sum bp ap bt kn u v,mass,finite_bias_screen bp ap bt kn xp u v];ring

theorem electric_fourth_sum {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) :
    let P:=fun h:ℝ=>RN.pressure (chartCharge h) (chartRadius β h)
    (∫w:ℝ,subtractedFourth β α b K electricSource electricSource w)=
      Real.pi*(3*(P b-P α)*(1/β)*K^4/8) := by
  rw [renormalized_fourth_sum bp ap bt kn];simp [forceSixth,dimensionfulSixth,physicalSubleading,physicalContinuum,electricSource];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
