import AdS4CFT3.StripThermalBoundaryEntropy
import Mathlib.Analysis.Convex.Continuous
/-! The physical width parametrization has the correct bulk horizon
limit at infinite width and the UV turning-depth limit at zero width. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

theorem width_positive {r:ℝ}(hr:r∈Ioo 0 1):0<width r:=by
  have h:=StripRT.widthConstant_pos.trans_le (slope_vacuum_lower hr)
  unfold width
  exact mul_pos (mul_pos (by norm_num) hr.1) h

theorem depth_horizon : Tendsto depth atTop (𝓝[<]1):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      let r:ℝ:=(max 0 x+1)/2
      have hr:r∈Ioo 0 1:=⟨by dsimp [r];linarith [le_max_left (0:ℝ) x],
        by dsimp [r];have h:max 0 x<1:=max_lt_iff.mpr ⟨by norm_num,hx⟩;linarith⟩
      have xr:x<r:=by dsimp [r];linarith [le_max_right (0:ℝ) x]
      filter_upwards [eventually_gt_atTop (width r)] with w hw
      have wp:0<w:=(width_positive hr).trans hw
      have eq:=depth_spec wp
      have rr:r<depth w:=by
        by_contra! h
        rcases eq_or_lt_of_le h with e|e
        · rw [←e,eq.2] at hw; exact (lt_irrefl _ hw).elim
        · have k:=width_strict eq.1 hr e;rw [eq.2] at k;linarith
      exact xr.trans rr
    · intro x hx
      filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
      exact (depth_spec hw).1.2.trans hx
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    exact (depth_spec hw).1.2

theorem depth_boundary : Tendsto depth (𝓝[>]0) (𝓝[>]0):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hx.trans (depth_spec hw).1.1
    · intro x hx
      let r:ℝ:=min x 1/2
      have m:0<min x 1:=lt_min hx (by norm_num)
      have hr:r∈Ioo 0 1:=⟨by dsimp [r];linarith,by dsimp [r];linarith [min_le_right x (1:ℝ)]⟩
      have rx:r<x:=by dsimp [r];linarith [min_le_left x (1:ℝ)]
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (width_positive hr)).filter_mono nhdsWithin_le_nhds] with w hw hwr
      have eq:=depth_spec hw
      have dr:depth w<r:=by
        by_contra! h
        rcases eq_or_lt_of_le h with e|e
        · rw [e,eq.2] at hwr;exact (lt_irrefl _ hwr).elim
        · have l:=width_strict hr eq.1 e;rw [eq.2] at l;linarith
      exact dr.trans rx
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (depth_spec hw).1.1

theorem entropy_extensive : Tendsto (fun w=>finiteEntropy w/w) atTop (𝓝 1):=by
  have h:=area_per_width_horizon.comp depth_horizon
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  change area (depth w)/width (depth w)=finiteEntropy w/w
  rw [(depth_spec hw).2,entropy_exact hw]

theorem entropy_continuous : ContinuousOn finiteEntropy (Ioi (0:ℝ)):=
  entropy_concave.continuousOn isOpen_Ioi

#print axioms depth_horizon
#print axioms depth_boundary
#print axioms entropy_extensive
end AdS4CFT3.StripThermal
