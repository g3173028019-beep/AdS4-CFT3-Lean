import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdStaticPositive
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalPartnerPhysical
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousOpticalPassivity
/-!
# Actual extremal homogeneous optical Green function, including arbitrary-path DC

The transformed physical optical solution is regular for
nonzero causal frequency and its source is nowhere zero.
The partner's true zero-frequency source sum is positive,
so the exact same response quotient is continuous through
s=0, where its value is exactly −1. Every nonzero causal
frequency is identified with the genuine unit Dirichlet
Einstein-Maxwell optical master by actual slope readout.
This solves the threshold limiting-absorption obstruction
with no restriction to the positive Euclidean ray.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def thresholdOpticalSource (s:ℂ):ℂ:= -thresholdUVSlope 1 s-(1+s)*thresholdUVField 1 s
def thresholdOpticalNormal (s:ℂ):ℂ:=(1+s+s^2)*thresholdUVField 1 s+thresholdUVSlope 1 s
def thresholdOpticalGreen (s:ℂ):ℂ:=thresholdOpticalNormal s/thresholdOpticalSource s
def thresholdOpticalSigma (s:ℂ):ℂ:=thresholdOpticalGreen s/(-s)

lemma threshold_optical_source_nonzero_all {s:ℂ} (S:s∈closedRight):
    thresholdOpticalSource s≠0:=by
  by_cases E:s=0
  · subst s
    have A:thresholdOpticalSource 0= -(thresholdUVField 1 0+thresholdUVSlope 1 0):=by
      unfold thresholdOpticalSource
      ring
    rw [A]
    exact neg_ne_zero.mpr threshold_static_UV_sum_nonzero
  · have H:thresholdOpticalField s (thresholdSelected 1 s) 0=thresholdOpticalSource s:=
      (threshold_actual_optical_UV s (thresholdSelected 1 s)).1
    rw [←H]
    exact threshold_optical_source_ne S E

theorem actual_threshold_optical_Green_regular:
    DifferentiableOn ℂ thresholdOpticalGreen openRight∧ContinuousOn thresholdOpticalGreen closedRight:=by
  let Y:=thresholdUVField 1
  let D:=thresholdUVSlope 1
  have Yh:=threshold_UV_field_hol 1
  have Dh:=threshold_UV_slope_hol 1
  have Yc:=threshold_UV_field_closed 1
  have Dc:=threshold_UV_slope_closed 1
  have sh:DifferentiableOn ℂ (fun s:ℂ=>s) openRight:=differentiableOn_id
  have sc:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  have Nh:DifferentiableOn ℂ thresholdOpticalNormal openRight:=
    ((((differentiableOn_const 1).add sh).add (sh.pow 2)).mul Yh).add Dh
  have Dh':DifferentiableOn ℂ thresholdOpticalSource openRight:=
    Dh.neg.sub (((differentiableOn_const 1).add sh).mul Yh)
  have Nc:ContinuousOn thresholdOpticalNormal closedRight:=
    ((((continuousOn_const.add sc).add (sc.pow 2))).mul Yc).add Dc
  have Dc':ContinuousOn thresholdOpticalSource closedRight:=
    Dc.neg.sub ((continuousOn_const.add sc).mul Yc)
  exact ⟨Nh.div Dh' (fun s S=>threshold_optical_source_nonzero_all (open_closed S)),
    Nc.div Dc' (fun s S=>threshold_optical_source_nonzero_all S)⟩

theorem threshold_green_zero:thresholdOpticalGreen 0= -1:=by
  have N:thresholdOpticalNormal 0=thresholdUVField 1 0+thresholdUVSlope 1 0:=by
    simp [thresholdOpticalNormal]
  have D:thresholdOpticalSource 0= -(thresholdUVField 1 0+thresholdUVSlope 1 0):=by
    unfold thresholdOpticalSource;ring
  unfold thresholdOpticalGreen
  rw [N,D]
  field_simp [threshold_static_UV_sum_nonzero]

/-- Actual physical unit optical solution at every nonzero
closed causal complex frequency, including the real axis. -/
theorem actual_threshold_optical_green_source {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    ∃L D:ℝ→ℂ,RegularEF 3 0 0 s L D∧L 0=1∧canonical s L D=thresholdOpticalGreen s:=by
  let F:=thresholdOpticalField s (thresholdSelected 1 s)
  let G:=thresholdOpticalSlope s (thresholdSelected 1 s)
  have A:=threshold_actual_optical_regular S s0 (threshold_selected_single S s0 1)
  have E:F 0=thresholdOpticalSource s:=(threshold_actual_optical_UV s (thresholdSelected 1 s)).1
  have N:canonical s F G=thresholdOpticalNormal s:=(threshold_actual_optical_UV s (thresholdSelected 1 s)).2
  let r:ℂ:=(thresholdOpticalSource s)⁻¹
  let L:=fun u=>r*F u
  let D:=fun u=>r*G u
  have H:L 0=1:=by unfold L r;rw [E,inv_mul_cancel₀ (threshold_optical_source_nonzero_all S)]
  refine ⟨L,D,A.scale r,H,?_⟩
  have K:canonical s L D=r*canonical s F G:=by unfold L D canonical;ring
  rw [K,N]
  unfold r thresholdOpticalGreen
  ring

theorem actual_threshold_optical_green_all {s:ℂ} (S:s∈closedRight):
    ∃L D:ℝ→ℂ,RegularEF 3 0 0 s L D∧L 0=1∧canonical s L D=thresholdOpticalGreen s:=by
  by_cases E:s=0
  · subst s
    let L:=HomogeneousStatic.optical 3 1
    let D:=fun _ :ℝ=>HomogeneousStatic.opticalD 3 1
    have A:=HomogeneousStatic.actual_polynomial_regular (by norm_num:0≤(3:ℝ)) (1:ℂ)
    refine ⟨L,D,A,by simp [L,HomogeneousStatic.optical],?_⟩
    rw [threshold_green_zero]
    norm_num [L,D,canonical,HomogeneousStatic.opticalD,HomogeneousStatic.gamma]
  · exact actual_threshold_optical_green_source S E

theorem actual_threshold_optical_sigma_positive {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    0<(thresholdOpticalSigma s).re:=by
  obtain ⟨L,D,A,L0,H⟩:=actual_threshold_optical_green_source S s0
  have P:=HomogeneousOptical.actual_homogeneous_optical_positive_real (by norm_num:0<(3:ℝ)) le_rfl S s0 A L0
  rw [H] at P
  exact P

/-- The exact extremal Drude residue, approached by any
nonzero frequency within the closed retarded half-plane. -/
theorem actual_extremal_threshold_Drude:
    Tendsto (fun s=>s*thresholdOpticalSigma s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 1):=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have C:ContinuousWithinAt thresholdOpticalGreen closedRight 0:=actual_threshold_optical_Green_regular.2 0 S
  have L:=C.neg.tendsto
  change Tendsto (fun s=> -thresholdOpticalGreen s) (𝓝[closedRight] 0) (𝓝 (-thresholdOpticalGreen 0)) at L
  rw [threshold_green_zero,neg_neg] at L
  apply (L.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  unfold thresholdOpticalSigma
  field_simp [s0]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
