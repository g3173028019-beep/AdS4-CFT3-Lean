import AdS4CFT3.DiskQESCovariantRadialSmallMap

/-! # True small independent radial source solution of the coupled Hamilton BVP

On the complete small box, the UV prefix spatial response has
norm Lipschitz constant 3/4, while the normalized axis-tail
backreaction has constant at most 1/16. Banach supplies an
actual unique nearby pair, for any independent continuous
radial state forces in the stated small sup-norm balls.
The temporal current is not an arbitrary independent unknown:
it is the exact normalized tail of the prescribed time force.
This establishes existence of the coupled radial stationarity
equations; it is not by itself a global covariant saddle theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_small_spatial_response_lipschitz (v w : CovariantRadialBox) (k : RadialClosedHeight)
    (K : ‖k‖≤1/16):
    ‖radialClosedPrefix (radialSmallSpatialMap v k)-radialClosedPrefix (radialSmallSpatialMap w k)‖≤
      (3/4)*‖v.1-w.1‖ := by
  rw [←radial_closed_prefix_sub]
  have A:=radial_closed_prefix_weight_bound (radialSmallSpatialMap v k-radialSmallSpatialMap w k)
    (M:=(9/4)*‖v.1-w.1‖) (by positivity) (by
      intro t
      obtain ⟨H,Y⟩:=radial_small_box_bounds v t
      obtain ⟨H',Y'⟩:=radial_small_box_bounds w t
      obtain ⟨D,E⟩:=radial_small_box_difference v w t
      have K0:|k t|≤1/16:=(k.norm_coe_le_norm t).trans K
      have B:|radialSmallSpatialMap v k t-radialSmallSpatialMap w k t|≤(9/4)*(t:ℝ)^2*‖v.1-w.1‖:=
        (radial_small_slope_lipschitz t.2 H H' Y Y' K0 D E).1
      change |radialSmallSpatialMap v k t-radialSmallSpatialMap w k t|≤_
      exact B.trans_eq (by ring))
  linarith only [A]

theorem radial_small_backreaction_lipschitz (v w : CovariantRadialBox) (k : RadialClosedHeight)
    (K : ‖k‖≤1/16):
    ‖radialSmallBackreaction v k-radialSmallBackreaction w k‖≤(1/16)*‖v.1-w.1‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  obtain ⟨H,Y⟩:=radial_small_box_bounds v t
  obtain ⟨H',Y'⟩:=radial_small_box_bounds w t
  obtain ⟨D,E⟩:=radial_small_box_difference v w t
  have K0:|k t|≤1/16:=(k.norm_coe_le_norm t).trans K
  have B:|radialSmallTemporalMap v k t-radialSmallTemporalMap w k t|≤(t:ℝ)^2*‖v.1-w.1‖:=
    (radial_small_slope_lipschitz t.2 H H' Y Y' K0 D E).2
  have T0:(t:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ t.2.1 t.2.2 2
  have B0:|radialSmallTemporalMap v k t-radialSmallTemporalMap w k t|≤‖v.1-w.1‖:=
    B.trans (by nlinarith only [mul_le_mul_of_nonneg_right T0 (norm_nonneg (v.1-w.1))])
  change |radialSmallTemporalMap v k t*(radialClosedAxisWeight*k) t-
    radialSmallTemporalMap w k t*(radialClosedAxisWeight*k) t|≤_
  rw [←sub_mul,abs_mul]
  have J:=radial_small_axis_bound k K t
  nlinarith only [mul_le_mul B0 J (abs_nonneg _) (norm_nonneg (v.1-w.1))]

theorem radial_small_response_lipschitz (v w : CovariantRadialBox) (k Fs : RadialClosedHeight)
    (K : ‖k‖≤1/16):
    ‖radialSmallResponse v k Fs-radialSmallResponse w k Fs‖≤(3/4)*‖v.1-w.1‖ := by
  have H:=radial_small_spatial_response_lipschitz v w k K
  have Y:=radial_small_backreaction_lipschitz v w k K
  have E:‖-radialClosedTailAverage (radialSmallBackreaction v k+Fs)-
      -radialClosedTailAverage (radialSmallBackreaction w k+Fs)‖≤(3/4)*‖v.1-w.1‖:=by
    rw [neg_sub_neg,←radial_closed_tail_sub,add_sub_add_right_eq_sub]
    have L:=radial_closed_tail_norm_le (radialSmallBackreaction w k-radialSmallBackreaction v k)
    have E0:‖radialSmallBackreaction w k-radialSmallBackreaction v k‖≤(1/16)*‖v.1-w.1‖:=by
      rwa [norm_sub_rev]
    linarith only [L,E0,norm_nonneg (v.1-w.1)]
  unfold radialSmallResponse
  change max ‖radialClosedPrefix (radialSmallSpatialMap v k)-radialClosedPrefix (radialSmallSpatialMap w k)‖
    ‖-radialClosedTailAverage (radialSmallBackreaction v k+Fs)-
      -radialClosedTailAverage (radialSmallBackreaction w k+Fs)‖≤_
  exact max_le H E

theorem radial_small_response_contracting (k Fs : RadialClosedHeight)
    (K : ‖k‖≤1/16) (S : ‖Fs‖≤1/32):
    ContractingWith (3/4:NNReal) (radialSmallResponseBox k Fs K S) := by
  refine ⟨by norm_num,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (radialSmallResponse v k Fs) (radialSmallResponse w k Fs)≤(3/4)*dist v.1 w.1
  simpa only [dist_eq_norm] using radial_small_response_lipschitz v w k Fs K

theorem actual_radial_covariant_small_source_fixedpoint (Fs Ft : RadialClosedHeight)
    (S : ‖Fs‖≤1/32) (T : ‖Ft‖≤1/16):
    ∃! v : CovariantRadialBox,
      radialSmallResponse v (radialClosedTailAverage Ft) Fs=v.1 := by
  let k:=radialClosedTailAverage Ft
  have K:‖k‖≤1/16:=(radial_closed_tail_norm_le Ft).trans T
  letI:=radial_small_box_complete
  let F:=radialSmallResponseBox k Fs K S
  have C:=radial_small_response_contracting k Fs K S
  obtain ⟨v,V,_⟩:=C.exists_fixedPoint (⟨0, by simp⟩ : CovariantRadialBox) (edist_ne_top _ _)
  refine ⟨v,congrArg Subtype.val V,?_⟩
  intro w W
  have W0:F w=w:=Subtype.ext W
  have V0:F v=v:=V
  have D:dist w v≤(3/4)*dist w v:=by
    have J:=C.2.dist_le_mul w v
    change dist (F w) (F v)≤(3/4)*dist w v at J
    simpa only [W0,V0] using J
  exact dist_eq_zero.mp (by linarith only [D,dist_nonneg (x:=w) (y:=v)])

#print axioms actual_radial_covariant_small_source_fixedpoint
end AdS4CFT3.DiskQES.Covariant
