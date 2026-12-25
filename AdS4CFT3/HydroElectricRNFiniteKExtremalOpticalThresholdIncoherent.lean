import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdGreen
/-!
# Genuine extremal pole-subtracted optical conductivity through zero

The checked Darboux UV numerator plus its source is exactly
s² times the partner boundary field. Therefore the actual
extremal optical conductivity minus its Drude pole has a
continuous extension vanishing at zero, with an exact
first nonzero scaled coefficient. No frequency derivative of
the degenerate horizon normalization is assumed.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def thresholdOpticalIncoherent (s:ℂ):ℂ:=
  -s*thresholdUVField 1 s/thresholdOpticalSource s

lemma threshold_source_closed:ContinuousOn thresholdOpticalSource closedRight:=
  (threshold_UV_slope_closed 1).neg.sub ((continuousOn_const.add continuousOn_id).mul (threshold_UV_field_closed 1))

theorem actual_threshold_incoherent_exact {s:ℂ} (S:s∈closedRight):
    thresholdOpticalGreen s+1= -s*thresholdOpticalIncoherent s:=by
  have z:=threshold_optical_source_nonzero_all S
  unfold thresholdOpticalIncoherent thresholdOpticalGreen
  field_simp [z]
  unfold thresholdOpticalNormal thresholdOpticalSource
  ring

theorem actual_threshold_incoherent_closed:ContinuousOn thresholdOpticalIncoherent closedRight:=
  (continuousOn_id.neg.mul (threshold_UV_field_closed 1)).div threshold_source_closed
    (fun s S=>threshold_optical_source_nonzero_all S)

theorem actual_threshold_incoherent_zero:thresholdOpticalIncoherent 0=0:=by simp [thresholdOpticalIncoherent]

theorem actual_threshold_regular_conductivity_limit:
    Tendsto (fun s=>thresholdOpticalSigma s-1/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
  have T:=(actual_threshold_incoherent_closed 0 (by simp [closedRight])).tendsto
  rw [actual_threshold_incoherent_zero] at T
  apply (T.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  have Q:=actual_threshold_incoherent_exact S.1
  unfold thresholdOpticalSigma
  field_simp [s0]
  linear_combination (norm:=ring) Q

theorem actual_threshold_subleading_optical:
    Tendsto (fun s=>(thresholdOpticalSigma s-1/s)/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (thresholdUVField 1 0/(thresholdUVField 1 0+thresholdUVSlope 1 0))) :=by
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have T:=((threshold_UV_field_closed 1).neg.div threshold_source_closed
    (fun s S=>threshold_optical_source_nonzero_all S) 0 Z).tendsto
  have E:-(thresholdUVField 1 0)/thresholdOpticalSource 0=
      thresholdUVField 1 0/(thresholdUVField 1 0+thresholdUVSlope 1 0):=by
    have H:thresholdOpticalSource 0= -(thresholdUVField 1 0+thresholdUVSlope 1 0):=by unfold thresholdOpticalSource;ring
    rw [H,neg_div_neg_eq]
  change Tendsto (fun s=> -(thresholdUVField 1 s)/thresholdOpticalSource s) (𝓝[closedRight] 0)
    (𝓝 (-(thresholdUVField 1 0)/thresholdOpticalSource 0)) at T
  rw [E] at T
  apply (T.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  have P:=actual_threshold_incoherent_exact S.1
  have E:thresholdOpticalSigma s-1/s=thresholdOpticalIncoherent s:=by
    unfold thresholdOpticalSigma
    field_simp [s0]
    linear_combination (norm:=ring) -P
  rw [E,thresholdOpticalIncoherent]
  field_simp [s0,threshold_optical_source_nonzero_all S.1] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
