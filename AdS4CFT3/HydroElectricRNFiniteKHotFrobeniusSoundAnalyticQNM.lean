import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundTipAnalytic
/-!
# The genuine damped sound QNM has an analytic horizon germ
The experimentally relevant polar Robin mode is selected by
the verified simple source zero, then reconstructed from
the same true axial chart. The resulting actual polar
field has an analytic horizon germ and is not merely
continuous at the future tip.
-/
noncomputable section
set_option maxHeartbeats 130000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

theorem actual_hot_sound_analytic_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r)
    (rh:r<soundAttenuation a) {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧meromorphicOrderAt (soundContinuedPolar a K ha.le hot) s=(-1)∧
      ∃Y D:ℝ→ℂ,Polar.Regular a K (rootP a K) s Y D∧robin K (rootP a K) s Y D=0∧Y 0≠0∧
        AnalyticAt ℝ (polarLocalTip a K (rootP a K) s) 1∧
        EqOn Y (polarLocalTip a K (rootP a K) s) (Icc (1-shearMatch a) 1):=by
  filter_upwards [actual_hot_sound_QNM ha hot r0 rh L LR,
    sound_physical_disk_eventual ha.le (shearJointDomain_mem_nhds ha.le hot) ell (soundQNMCenter a) r,
    actual_sound_value_nonzero_disk ha.le hot L (soundQNMCenter a) r,self_mem_nhdsWithin] with ε E P N EP
  obtain ⟨d,D,H,Z,F,M,O,I⟩:=E
  have A:=actual_sound_analytic_partner ha hot (sq_pos_of_pos (show 0<ε from EP)) (P d (ball_subset_closedBall D))
  obtain ⟨Y,V,B,Y0,R,G,C⟩:=A
  have YN:Y 0≠0:=by rw [Y0];exact N d (ball_subset_closedBall D)
  exact ⟨d,D,H,O,Y,V,B,R.trans Z,YN,G,C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
