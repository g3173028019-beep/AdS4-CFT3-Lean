import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdAnalyticUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalTensorActualCubic
/-!
# Actual extremal homogeneous tensor normal coefficient and Kubo threshold

The physical normalized master's exact UV slope is the
analytic threshold slope, with static value one. The
actual Schwarzschild tensor cubic normal coefficient,
after the quadratic source contact correction, is
(s³−sD₀)/3. Its Kubo quotient tends to −1/3 along arbitrary
causal complex paths. This is a true radial Einstein
solution and true UV limit at every nonzero frequency,
not a formal Taylor coefficient or a Euclidean extrapolation.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous Polar.Extremal

def shearThresholdTensorNormal (s:ℂ):ℂ:=(s^3-s*shearThresholdNormalizedSlope s)/3

theorem actual_shear_threshold_unit_tensor {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    ∃Y D:ℝ→ℂ,RegularEF 3 0 (c0 3) s Y D∧Y 0=s∧D 0=shearThresholdNormalizedSlope s:=by
  let r:ℂ:=(shearThresholdSourceFactor s)⁻¹
  let Y:=fun u=>r*shearThresholdIncoming s u
  let D:=fun u=>r*shearThresholdIncomingD s u
  have A:=shear_threshold_actual_regular S s0
  have n:=shear_threshold_source_factor_nonzero S
  refine ⟨Y,D,A.scale r,?_,?_⟩
  · unfold Y r
    rw [true_shear_threshold_source_factor S s0]
    field_simp [n]
  · unfold D r shearThresholdNormalizedSlope shearThresholdRawSlope
    ring

lemma ext_tensor_phase_continuity (s:ℂ):
    ContinuousOn (phase 3 s) (Ico 0 1)∧ContinuousOn (extTensorPhaseD s) (Ico 0 1):=by
  constructor
  · intro u U;exact (ext_phaseD U s).continuousAt.continuousWithinAt
  · intro u U
    rcases U.1.eq_or_lt with E|E
    · subst u
      obtain ⟨_,_,_,_,H,_⟩:=ext_tensor_phase_UV s
      exact H.continuousAt.continuousWithinAt
    · exact (ext_tensor_phase_actual (s:=s) ⟨E,U.2⟩).2.continuousAt.continuousWithinAt

lemma ext_tensor_Sch_continuity {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF 3 0 (c0 3) s Y D):
    ContinuousOn (extTensorSch s Y D) (Ico 0 1)∧ContinuousOn (extTensorSchD s Y D) (Ico 0 1):=by
  obtain ⟨P,E⟩:=ext_tensor_phase_continuity s
  have HC:ContinuousOn (tensorH 3 s Y D) (Ico 0 1):=(ext_tensor_H_cont A).mono Ico_subset_Icc_self
  have HD:ContinuousOn (tensorHd Y D) (Ico 0 1):=(ext_tensor_Hd_cont A).mono Ico_subset_Icc_self
  unfold extTensorSch extTensorSchD
  exact ⟨P.mul HC,(E.mul HC).add (P.mul HD)⟩

theorem actual_extremal_tensor_cubic_limit {s:ℂ} (S:s∈closedRight) (s0:s≠0) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D) {R:ℂ} (Y0:Y 0=s*R):
    Tendsto (fun u:ℝ=>(extTensorSch s Y D u-R+(s^2*R/2)*(u:ℂ)^2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 ((s^3*R-s*D 0)/3)):=by
  obtain ⟨p0,p1,p2,_,_,_⟩:=ext_tensor_phase_UV s
  obtain ⟨h0,_,_,J⟩:=actual_ext_tensor_Schwarzschild_UV S s0 A Y0
  obtain ⟨GC,DC⟩:=ext_tensor_Sch_continuity A
  have T0:tensorH 3 s Y D 0=R:=tensor_uv s0 R Y0
  have T1:tensorHd Y D 0=s*R:=by simp [tensorHd,Y0]
  have T2:extremalTensorSecond s Y D 0=0:=by simp [extremalTensorSecond]
  have d0:extTensorSchD s Y D 0=0:=by unfold extTensorSchD;rw [p0,p1,T0,T1];ring
  have dd0:extTensorSchDD s Y D 0=2*(-s^2*R/2):=by
    unfold extTensorSchDD
    rw [p0,p1,p2,T0,T1,T2]
    ring
  have J':HasDerivWithinAt (extTensorSchDD s Y D) (6*((s^3*R-s*D 0)/3)) (Ici 0) 0:=
    J.congr_deriv (by ring)
  have L:=complex_actual_cubic_from_chain GC DC (fun u U=>(actual_ext_tensor_Schwarzschild_jets S s0 A U).1)
    (fun u U=>(actual_ext_tensor_Schwarzschild_jets S s0 A U).2) d0 dd0 J'
  rw [h0] at L
  apply L.congr'
  filter_upwards [] with u
  ring

/-- The actual source-normalized tensor field has the closed
C² metric and genuine direct Einstein rows on the full
open exterior, and the physical radial cubic coefficient
is exactly this analytic threshold response. -/
theorem actual_extremal_shear_threshold_normal {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    ∃Y D:ℝ→ℂ,RegularEF 3 0 (c0 3) s Y D∧Y 0=s∧D 0=shearThresholdNormalizedSlope s∧
      tensorH 3 s Y D 0=1∧RadialC2 (tensorH 3 s Y D)∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,homogeneousTensorEinstein (axialEFBackground 0 s u) s
        (tensorH 3 s Y D u) (tensorHd Y D u) (extremalTensorSecond s Y D u) i j=0)∧
      (∀u,∀i j:Fin 4,homogeneousTensorDensity 3 (f 3 u:ℂ) (tensorH 3 s Y D u) i j=0)∧
      Tendsto (fun u:ℝ=>(extTensorSch s Y D u-1+s^2/2*(u:ℂ)^2)/(u:ℂ)^3)
        (𝓝[>](0:ℝ)) (𝓝 (shearThresholdTensorNormal s)):=by
  obtain ⟨Y,D,A,Y0,D0⟩:=actual_shear_threshold_unit_tensor S s0
  have U0:Y 0=s*1:=by rw [Y0,mul_one]
  refine ⟨Y,D,A,Y0,D0,tensor_uv s0 1 U0,extremal_tensor_c2 S s0 A,?_,
    fun u i j=>homogeneous_tensor_density_zero _ _ _ i j,?_⟩
  · intro u U i j
    let b:=axialEFBackground 0 s u
    obtain ⟨_,hx,hf,hfp,BG⟩:=axial_EF_background_identity 0 s U.1.ne'
    have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
    have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
    have Z:homogeneousTensorResidual b s (tensorH 3 s Y D u) (tensorHd Y D u) (extremalTensorSecond s Y D u)=0:=by
      rw [homogeneous_tensor_residual_wave b s _ _ _ BG]
      change _=0
      rw [show b.f=(f 3 u:ℂ) from hf,show b.fp=(fp 3 u:ℂ) from hfp,show b.x=(u:ℂ) from hx]
      rw [extremal_tensor_wave s0 U,neg_zero,zero_div]
    exact homogeneous_tensor_all_zero b s _ _ _ a0 x0 Z i j
  · have T:=actual_extremal_tensor_cubic_limit S s0 A U0
    rw [D0,mul_one,mul_one] at T
    exact T

theorem extremal_shear_tensor_normal_regular:
    DifferentiableOn ℂ shearThresholdTensorNormal openRight∧ContinuousOn shearThresholdTensorNormal closedRight:=by
  have S:DifferentiableOn ℂ (fun s:ℂ=>s) openRight:=differentiableOn_id
  have C:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  exact ⟨((S.pow 3).sub (S.mul shear_threshold_normalized_slope_regular.1)).div_const 3,
    ((C.pow 3).sub (C.mul shear_threshold_normalized_slope_regular.2)).div_const 3⟩

/-- The true extremal shear Kubo coefficient in unit source
and normalized cubic stress conventions, approached along
*any* nonzero causal complex frequency path. -/
theorem actual_extremal_shear_Kubo_threshold:
    Tendsto (fun s=>shearThresholdTensorNormal s/s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 (-(1/3:ℂ))) :=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have C:=shear_threshold_normalized_slope_regular.2 0 S
  have E:ContinuousWithinAt (fun s=>s^2) closedRight 0:=(continuous_id.pow 2).continuousWithinAt
  have T:=((E.sub C).div_const 3).tendsto
  change Tendsto (fun s:ℂ=>(s^2-shearThresholdNormalizedSlope s)/3) (𝓝[closedRight] 0) (𝓝 (((0:ℂ)^2-shearThresholdNormalizedSlope 0)/3)) at T
  rw [shear_threshold_normalized_slope_static] at T
  norm_num at T
  apply (T.mono_left (nhdsWithin_mono _ inter_subset_left)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have n:s≠0:=by simpa using S.2
  unfold shearThresholdTensorNormal
  field_simp [n]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
