import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalPartnerTip
import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousStaticOptical
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialRegularInverse
/-!
# True physical homogeneous extremal optical field from the threshold partner

Fill only the actual partner slope limit at the double horizon.
The checked Darboux jet transformation yields genuine
RegularEF optical fields and slopes on the full exterior,
including the future horizon. Their horizon value for a
unit partner is −s, not an artificially fixed optical
horizon normalization. Nonzero optical sources follow from
actual strong Dirichlet uniqueness.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def thresholdFilledSlope (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then 0 else thresholdSlope s Y x

lemma threshold_filled_slope_continuous {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    ContinuousOn (thresholdFilledSlope s Y) (Icc 0 1):=by
  have J:=threshold_momentum_continuous S A
  have P:ContinuousOn extP (Ioc 0 1):=fun x _=>(extPD_actual x).continuousAt.continuousWithinAt
  have Q:ContinuousOn (thresholdSlope s Y) (Ioc 0 1):=J.div P (fun x X=>ext_p_nonzero X)
  apply endpoint_filled_cont (G:=thresholdSlope s Y) (fun x X=>if_neg X.1.ne') _ Q
  simp only [thresholdFilledSlope,if_pos rfl]
  apply (threshold_actual_horizon_slope_zero S s0 A).congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  exact (if_neg (show 0<x from X).ne').symm

def thresholdOpticalField (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  darbouxOptical s Y (thresholdFilledSlope s Y) (1-u)
def thresholdOpticalSlope (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -darbouxOpticalD s Y (thresholdFilledSlope s Y) (1-u)

lemma threshold_darboux_radial_continuity {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    ContinuousOn (darbouxOptical s Y (thresholdFilledSlope s Y)) (Icc 0 1)∧
    ContinuousOn (darbouxOpticalD s Y (thresholdFilledSlope s Y)) (Icc 0 1):=by
  have D:=threshold_filled_slope_continuous S s0 A
  have P:ContinuousOn (fun x=>(p 3 x:ℂ)) (Icc 0 1):=fun x _=>(extPD_actual x).continuousAt.continuousWithinAt
  have W:Continuous (opticalW):=by unfold opticalW opticalG;fun_prop
  have G:Continuous (opticalG):=by unfold opticalG;fun_prop
  exact ⟨(P.neg.mul D).add ((W.continuousOn.sub continuousOn_const).mul A.continuous.continuousOn),
    (G.continuousOn.neg.mul A.continuous.continuousOn).add ((W.continuousOn.add continuousOn_const).mul D)⟩

theorem threshold_actual_optical_regular {s H:ℂ} {Y:ℝ→ℂ} (S:s∈closedRight) (s0:s≠0)
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    RegularEF 3 0 0 s (thresholdOpticalField s Y) (thresholdOpticalSlope s Y):=by
  obtain ⟨LC,DC⟩:=threshold_darboux_radial_continuity S s0 A
  constructor
  · exact LC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps
  · exact (DC.comp (continuous_const.sub continuous_id).continuousOn FiniteKStability.reverse_maps).neg
  · intro u U
    let x:=1-u
    have X:x∈Ioo (0:ℝ) 1:=reverse_chart_open U
    let D:=thresholdSlope s Y
    let DD:=thresholdAcceleration s Y
    have F:=darboux_optical_derivatives (threshold_field_deriv S s0 A X) (threshold_slope_deriv S A X)
      (threshold_actual_partner_equation s Y X)
    have E:=darboux_optical_exact_equation s Y D DD x (threshold_actual_partner_equation s Y X)
    have Eq:thresholdFilledSlope s Y=ᶠ[𝓝 x] D:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
      exact if_neg V.1.ne'
    have E1:darbouxOptical s Y (thresholdFilledSlope s Y)=ᶠ[𝓝 x] darbouxOptical s Y D:=by
      filter_upwards [Eq] with v V
      unfold darbouxOptical
      rw [V]
    have E2:darbouxOpticalD s Y (thresholdFilledSlope s Y)=ᶠ[𝓝 x] darbouxOpticalD s Y D:=by
      filter_upwards [Eq] with v V
      unfold darbouxOpticalD
      rw [V]
    have dx:thresholdFilledSlope s Y x=D x:=if_neg X.1.ne'
    have B1:darbouxOptical s Y (thresholdFilledSlope s Y) x=darbouxOptical s Y D x:=by unfold darbouxOptical;rw [dx]
    have B2:darbouxOpticalD s Y (thresholdFilledSlope s Y) x=darbouxOpticalD s Y D x:=by unfold darbouxOpticalD;rw [dx]
    have RX:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=Polar.reverseD u
    refine ⟨darbouxOpticalDD s Y D DD x,?_,?_,?_⟩
    · apply (((F.1.congr_of_eventuallyEq E1).scomp u RX)).congr_deriv
      unfold thresholdOpticalSlope
      change _=-darbouxOpticalD s Y (thresholdFilledSlope s Y) x
      rw [B2]
      simp [Complex.real_smul]
      rfl
    · apply (((F.2.congr_of_eventuallyEq E2).scomp u RX).neg).congr_deriv
      simp [Complex.real_smul]
      rfl
    · unfold thresholdOpticalField thresholdOpticalSlope
      change (f 3 u:ℂ)*darbouxOpticalDD s Y D DD x+((fp 3 u:ℂ)-2*s)*
        (-darbouxOpticalD s Y (thresholdFilledSlope s Y) x)-(V 3 0 0 u:ℂ)*darbouxOptical s Y (thresholdFilledSlope s Y) x=0
      rw [B1,B2]
      have H:1-x=u:=by unfold x;ring
      unfold load at E
      rw [ext_reverse_radial u,H] at E
      linear_combination (norm:=ring) E

lemma threshold_actual_optical_horizon {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) opticalPartnerLoad H Y):
    thresholdOpticalField s Y 1= -s*H:=by
  unfold thresholdOpticalField darbouxOptical
  simp [p,f,opticalW,thresholdFilledSlope,A.horizon]

lemma threshold_actual_optical_UV (s:ℂ) (Y:ℝ→ℂ):
    thresholdOpticalField s Y 0= -thresholdSlope s Y 1-(1+s)*Y 1∧
      canonical s (thresholdOpticalField s Y) (thresholdOpticalSlope s Y)=
        (1+s+s^2)*Y 1+thresholdSlope s Y 1:=by
  have E:=darboux_optical_UV s Y (thresholdFilledSlope s Y)
  unfold thresholdOpticalField thresholdOpticalSlope canonical
  have D:thresholdFilledSlope s Y 1=thresholdSlope s Y 1:=if_neg one_ne_zero
  simp only [sub_zero,D] at E ⊢
  exact E

theorem threshold_optical_source_ne {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    thresholdOpticalField s (thresholdSelected 1 s) 0≠0:=by
  let Y:=thresholdSelected 1 s
  let Q:=threshold_selected_single S s0 1
  let F:=thresholdOpticalField s Y
  let D:=thresholdOpticalSlope s Y
  let A:=threshold_actual_optical_regular S s0 Q
  intro E
  change F 0=0 at E
  have B:=A.scale 0
  have Eq:=axial_arbitrary_regular_unique (K:=0) (c:=0) (by norm_num) (by norm_num [rootEq]:rootEq 3 0 0) S s0 A B
    (show F 0=(fun u=>0*F u) 0 by simpa only [zero_mul] using E)
  have V:=Eq (show (1:ℝ)∈Icc 0 1 by norm_num)
  have H: F 1= -s:=by simpa using threshold_actual_optical_horizon Q
  change F 1=0*F 1 at V
  rw [H,zero_mul] at V
  exact s0 (neg_eq_zero.mp V)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
