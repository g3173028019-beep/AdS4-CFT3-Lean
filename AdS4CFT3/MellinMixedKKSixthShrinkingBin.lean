import AdS4CFT3.MellinMixedKKThresholdPhaseJet
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# The actual 11D endpoint bin and its sixth-edge signal

A detector measures a finite bin rather than the value of a density at
a point. Integrating the sixth residual over [x,1] raises its endpoint
power from 13/2 to 15/2 and changes the coefficient by precisely 2/15.
The measure here is ordinary physical charge, not the moment parameter.
-/
namespace AdS4CFT3.MellinMixedKKSixthShrinkingBin
open Real Set Filter MeasureTheory
open scoped Topology Interval
open MellinMixedKKAllEdgeOrders (y)
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKPhysicalChargeDensity (K physical predicted)
open MellinMixedKKThresholdPhaseJet (residual sixth_jet)
noncomputable section

def density (x:ℝ):ℝ:=physical x-predicted jet 6 x
def bin (x:ℝ):ℝ:=∫z in x..1,density z
def width (x:ℝ):ℝ:=(h x)^7*sqrt (h x)
def slope (x:ℝ):ℝ:= -(15/2)*(h x)^6*sqrt (h x)
theorem density_measurable:Measurable density:=by
  apply Measurable.sub _ (MellinMixedKKPhysicalChargeDensity.predicted_cont jet 6).measurable
  unfold physical;have := MellinMixedKKPhysicalChargeDensity.y_cont.measurable
  fun_prop
theorem density_cont {x:ℝ} (hx:0<x):ContinuousAt density x:=by
  apply ContinuousAt.sub _ (MellinMixedKKPhysicalChargeDensity.predicted_cont jet 6).continuousAt
  unfold physical;have Y:=MellinMixedKKPhysicalChargeDensity.y_cont.continuousAt (x:=x)
  have A:1+y x≠0:=by unfold y;positivity
  fun_prop (disch:=first|exact A|exact hx.ne')
theorem bin_deriv {x:ℝ} (hx:0<x):HasDerivAt bin (-density x) x:=by
  have I:IntervalIntegrable density volume x 1:=
    (MellinMixedKKPhysicalChargeDensity.physical_integrable x 1).sub
      ((MellinMixedKKPhysicalChargeDensity.predicted_cont jet 6).intervalIntegrable x 1)
  exact intervalIntegral.integral_hasDerivAt_left I
    density_measurable.aestronglyMeasurable.stronglyMeasurableAtFilter (density_cont hx)

theorem width_deriv {x:ℝ} (xu:x<1):HasDerivAt width (slope x) x:=by
  have dh:HasDerivAt h (-1) x:=by
    change HasDerivAt (fun y:ℝ=>1-y) (-1) x
    convert! (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> norm_num
  have pos:0<h x:=sub_pos.mpr xu
  have dr:=((dh.pow 7).mul (dh.sqrt pos.ne'))
  convert! dr using 1
  unfold slope
  simp only [Pi.pow_apply]
  field_simp [(sqrt_pos.mpr pos).ne']
  ring_nf
  rw [sq_sqrt pos.le];ring

theorem mass_limit:Tendsto (fun x=>bin x/width x) (𝓝[<] 1)
    (𝓝 (33472*sqrt 2/(32175*π))):=by
  have B:bin 1=0:=by simp [bin]
  have W:width 1=0:=by norm_num [width,h]
  have Z:Tendsto bin (𝓝[<] 1) (𝓝 0):=by
    simpa only [B] using (bin_deriv (x:=1) zero_lt_one).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have C:Continuous width:=by unfold width h;fun_prop
  have U:Tendsto width (𝓝[<] 1) (𝓝 0):=by
    simpa only [W] using (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  refine HasDerivAt.lhopital_zero_left_on_Ioo (a:=0) (by norm_num) (fun _ h=>bin_deriv h.1)
    (fun _ h=>width_deriv h.2) ?_ Z U ?_
  · intro x hx;have hp:0<h x:=sub_pos.mpr hx.2
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hp.ne')) (sqrt_pos.mpr hp).ne'
  · have L:=sixth_jet.const_mul (2/15:ℝ)
    have val:(2/15:ℝ)*(16736*sqrt 2/(2145*π))=33472*sqrt 2/(32175*π):=by ring
    rw [val] at L
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp:0<h x:=sub_pos.mpr hx
    unfold MellinMixedKKThresholdPhaseJet.residual density slope
    field_simp [hp.ne',(sqrt_pos.mpr hp).ne'] <;> ring
#print axioms mass_limit
end
end AdS4CFT3.MellinMixedKKSixthShrinkingBin
