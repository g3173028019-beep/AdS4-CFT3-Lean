import AdS4CFT3.DiskQESAngularRadialAffineCurrentClosedTrace
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph
import AdS4CFT3.DiskQESAngularStateModeUVFlux

/-!
# Exact nonlinear radial normalizable UV coefficient
The natural exact tail current reaches the actual rim
load J₀=−ε∫F. The nonlinear inverse-current gap tends to
one because its correction is t⁴J²/(1−t²). Therefore the
genuine nonlinear slope has finite t² coefficient J₀ and
the actual closed primitive has cubic coefficient J₀/3.
This is the true exact normalizable boundary readout for
the actual small radial source, not just a weak bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_affine_exact_gap_rim_limit {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (fun t=>exactRadialCurrentGap t (radialAffineStateCurrent eps F t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have L:=radial_affine_current_rim_limit S
  have Z:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=continuous_id.continuousAt.continuousWithinAt.tendsto
  have A:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    unfold ang
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero] using (tendsto_const_nhds.sub (Z.pow 2))
  have R: Tendsto (fun t=>t^4*(radialAffineStateCurrent eps F t)^2/ang t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=((Z.pow 4).mul (L.pow 2)).div A (by norm_num)
    convert E using 1 <;>simp [Pi.div_apply]
  have L1:Tendsto (fun _:ℝ=>(1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1):=tendsto_const_nhds
  have E:=L1.sub R
  rw [sub_zero] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  unfold exactRadialCurrentGap radialWeight
  field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

theorem radial_affine_normalizable_coefficient {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    let J0:=-eps*(∫x in (0:ℝ)..1,F x)
    Tendsto (fun t=>deriv (radialAffinePrimitive eps F) t/t^2) (𝓝[>] (0:ℝ)) (𝓝 J0) ∧
      Tendsto (fun t=>radialAffinePrimitive eps F t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (J0/3)) := by
  dsimp only
  have A:=radial_affine_exact_gap_rim_limit S
  have B:=continuous_sqrt.continuousAt (x:=(1:ℝ)) |>.tendsto |>.comp A
  rw [sqrt_one] at B
  have L:=radial_affine_current_rim_limit S
  have E:=L.div B (by norm_num)
  rw [div_one] at E
  have J:Tendsto (fun t=>radialWeight t*deriv (radialAffinePrimitive eps F) t) (𝓝[>] (0:ℝ))
      (𝓝 (-eps*(∫x in (0:ℝ)..1,F x))) := by
    apply E.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    change radialAffineStateCurrent eps F t/sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t))=
      radialWeight t*deriv (radialAffinePrimitive eps F) t
    rw [(radial_affine_primitive_derivative S T).deriv]
    unfold radialAffineNonlinearSlope exactRadialInverseSlope
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    field_simp [P.ne',(sqrt_pos.mpr (small_radial_affine_actual_gap_pos S T)).ne'] <;>ring
  have H:Tendsto (radialAffinePrimitive eps F) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L:=(radial_affine_primitive_continuous S).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
    rwa [radial_affine_primitive_rim_zero] at L
  exact actual_state_mode_flux_normalizable_height_coefficient
    (fun t T=>(radial_affine_primitive_derivative S T).differentiableAt) H J

#print axioms radial_affine_normalizable_coefficient
end AdS4CFT3.DiskQES.Angular
