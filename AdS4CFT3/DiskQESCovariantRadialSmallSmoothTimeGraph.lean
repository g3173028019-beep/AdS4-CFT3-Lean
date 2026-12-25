import AdS4CFT3.DiskQESCovariantRadialSmallGlobalPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Genuine differentiable ambient TimeGraph containing the actual disk

The global real depth primitive is a strict surjective order
isomorphism, with derivative everywhere ≥3/4. Its actual
inverse has the genuine inverse derivative. Composing the
global time primitive gives a differentiable ambient time
graph with |vertical slope|≤1/3, including the physical axis
join. This constructs the project's existing TimeGraph type
with its full chain-rule differential on arbitrary spatial
curves and strictly achronal slope norm ≤1/9, matching every
physical disk event and zero boundary time. No postulated
smooth extension or local inverse is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.globalDepthIso {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):ℝ≃oℝ:=
  StrictMono.orderIsoOfSurjective S.globalDepth S.global_depth_strict_mono S.global_depth_surjective

theorem SmallActualCovariantRadialSolution.global_depth_iso_apply {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t : ℝ):S.globalDepthIso t=S.globalDepth t:=rfl

theorem SmallActualCovariantRadialSolution.global_depth_inverse_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):
    HasDerivAt S.globalDepthIso.symm
      (radialClosedHeightExtension S.closedDepthRate (S.globalDepthIso.symm z))⁻¹ z := by
  have E:(3/4:ℝ)≤radialClosedHeightExtension S.closedDepthRate (S.globalDepthIso.symm z):=S.closed_depth_rate_lower _
  have D:HasDerivAt S.globalDepthIso (radialClosedHeightExtension S.closedDepthRate (S.globalDepthIso.symm z))
      (S.globalDepthIso.symm z):=S.global_depth_derivative _
  apply HasDerivAt.of_local_left_inverse S.globalDepthIso.symm.continuous.continuousAt D (by linarith only [E])
  exact Eventually.of_forall S.globalDepthIso.apply_symm_apply

def SmallActualCovariantRadialSolution.smoothAmbientVerticalTime {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):ℝ:=
  exp u*S.globalTime (S.globalDepthIso.symm (z/exp u))

def SmallActualCovariantRadialSolution.smoothAmbientVerticalSlope {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):ℝ:=
  radialClosedHeightExtension S.timeSlope (S.globalDepthIso.symm (z/exp u))/
    radialClosedHeightExtension S.closedDepthRate (S.globalDepthIso.symm (z/exp u))

theorem SmallActualCovariantRadialSolution.smooth_ambient_vertical_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):
    HasDerivAt (S.smoothAmbientVerticalTime u) (S.smoothAmbientVerticalSlope u z) z := by
  let t:=S.globalDepthIso.symm (z/exp u)
  have E:=S.global_depth_inverse_derivative (z/exp u)
  have F:=S.global_time_derivative t
  have D:HasDerivAt (fun z:ℝ=>z/exp u) (1/exp u) z:=(hasDerivAt_id' z).div_const _
  have H:=((F.comp (z/exp u) E).comp z D).const_mul (exp u)
  apply H.congr_deriv
  unfold SmallActualCovariantRadialSolution.smoothAmbientVerticalSlope t
  field_simp [(exp_pos u).ne']
  <;> ring

theorem SmallActualCovariantRadialSolution.smooth_ambient_vertical_slope_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):
    |S.smoothAmbientVerticalSlope u z|≤1/3 := by
  let t:=S.globalDepthIso.symm (z/exp u)
  have A:|radialClosedHeightExtension S.timeSlope t|≤1/4:=S.closed_time_rate_bound _
  have B:(3/4:ℝ)≤radialClosedHeightExtension S.closedDepthRate t:=S.closed_depth_rate_lower _
  have B0:0<radialClosedHeightExtension S.closedDepthRate t:=lt_of_lt_of_le (by norm_num) B
  unfold SmallActualCovariantRadialSolution.smoothAmbientVerticalSlope
  change |radialClosedHeightExtension S.timeSlope t/radialClosedHeightExtension S.closedDepthRate t|≤1/3
  rw [abs_div,abs_of_pos B0]
  exact (div_le_iff₀ B0).mpr (by linarith only [A,B])

def SmallActualCovariantRadialSolution.smoothAmbientTimeGraph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):TimeGraph where
  time := fun p=>S.smoothAmbientVerticalTime u p.z
  slope := fun p=>⟨0,0,S.smoothAmbientVerticalSlope u p.z⟩
  differential := by
    intro f v s V _
    have D:=S.smooth_ambient_vertical_derivative u (f s).z
    have E:=D.comp s V.z
    change HasDerivAt (fun x=>S.smoothAmbientVerticalTime u (f x).z)
        (S.smoothAmbientVerticalSlope u (f s).z*v.z) s at E
    apply E.congr_deriv
    unfold dot3
    dsimp
    ring
  achronal := by
    intro p _
    have E:=pow_le_pow_left₀ (abs_nonneg _) (S.smooth_ambient_vertical_slope_bound u p.z) 2
    rw [sq_abs] at E
    unfold norm3 dot3
    dsimp
    nlinarith only [E]

theorem SmallActualCovariantRadialSolution.smooth_ambient_strict_achronal {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p : UpperCoord):
    norm3 ((S.smoothAmbientTimeGraph u).slope p)≤1/9 := by
  have E:=pow_le_pow_left₀ (abs_nonneg _) (S.smooth_ambient_vertical_slope_bound u p.z) 2
  rw [sq_abs] at E
  unfold SmallActualCovariantRadialSolution.smoothAmbientTimeGraph norm3 dot3
  dsimp
  nlinarith only [E]

theorem SmallActualCovariantRadialSolution.smooth_ambient_matches_event {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    (S.smoothAmbientTimeGraph u).lift (S.actualEvent u t φ).spatial=S.actualEvent u t φ := by
  have E:(S.actualEvent u t φ).spatial.z=exp u*S.dimensionlessDepth t:=by
    unfold SmallActualCovariantRadialSolution.actualEvent centerEvent polarPoint cylindricalPoint
      SmallActualCovariantRadialSolution.dimensionlessDepth depth
    rw [exp_add]
    ring
  have E0:S.globalDepthIso.symm (S.dimensionlessDepth t)=t:=by
    rw [←S.global_depth_physical_eq T,←S.global_depth_iso_apply t]
    exact S.globalDepthIso.symm_apply_apply t
  unfold TimeGraph.lift SmallActualCovariantRadialSolution.smoothAmbientTimeGraph SmallActualCovariantRadialSolution.smoothAmbientVerticalTime
  dsimp only
  rw [E,show exp u*S.dimensionlessDepth t/exp u=S.dimensionlessDepth t by field_simp [(exp_pos u).ne'],
    E0,S.global_time_physical_eq T]
  rfl

theorem SmallActualCovariantRadialSolution.smooth_ambient_boundary_time_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.smoothAmbientVerticalTime u 0=0 := by
  have E0:S.globalDepthIso 0=0:=(S.global_depth_iso_apply 0).trans S.global_primitives_anchor.1
  have E:S.globalDepthIso.symm 0=0:=by
    calc
      _=S.globalDepthIso.symm (S.globalDepthIso 0):=congrArg S.globalDepthIso.symm E0.symm
      _=0:=S.globalDepthIso.symm_apply_apply 0
  unfold SmallActualCovariantRadialSolution.smoothAmbientVerticalTime
  rw [zero_div,E,S.global_primitives_anchor.2,mul_zero]

#print axioms SmallActualCovariantRadialSolution.smoothAmbientTimeGraph
#print axioms SmallActualCovariantRadialSolution.smooth_ambient_matches_event
end AdS4CFT3.DiskQES.Covariant
