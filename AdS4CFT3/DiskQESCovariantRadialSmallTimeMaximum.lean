import AdS4CFT3.DiskQESCovariantRadialSmallPhysicalPair
import AdS4CFT3.DiskQESCovariantTemporalVariationalCharacterization
import AdS4CFT3.DiskQESAngularRadialAffineAllTestFlux

/-! # Actual fixed-spatial maximum for the small coupled radial solution

The true time current equals the exact radial tail of the given
temporal state force. The established all-physical-test flux
identity applies to this actual current irrespective of the
nonlinear coupled spatial shape. The pointwise concavity support
then proves actual finite-energy temporal optimality against
arbitrary angular-dependent physical competitors (not only
radial ones). This is the time half of the actual saddle.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.temporal_source_affine {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    SmallRadialAffineState 1 (fun t=> -radialClosedHeightExtension Ft t) := by
  have C:Continuous (fun t=> -radialClosedHeightExtension Ft t):=(radial_closed_height_extension_continuous Ft).neg
  have B:∀t,‖-radialClosedHeightExtension Ft t‖≤1/16:=by
    intro t;rw [norm_neg];exact (radial_closed_height_extension_bound Ft t).trans S.temporalSmall
  exact ⟨actual_bounded_radial_source_memLp C.measurable B,C.measurable,
    fun _ _=>C.continuousAt,zero_le_one,by
      rw [one_mul]
      exact (actual_bounded_radial_source_L2 (by norm_num) C.measurable B).trans_lt (by norm_num)⟩

theorem SmallActualCovariantRadialSolution.temporal_current_tail {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.Jt t=radialAffineStateCurrent 1 (fun s=> -radialClosedHeightExtension Ft s) t := by
  unfold SmallActualCovariantRadialSolution.Jt SmallActualCovariantRadialSolution.timeNorm radialAffineStateCurrent
  rw [radial_closed_height_extension_eq _ T,radial_closed_tail_identity Ft ⟨t,T⟩,intervalIntegral.integral_neg]
  ring

theorem SmallActualCovariantRadialSolution.time_work_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {τ : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph τ):
    Integrable (fun x=>S.Jt x.1*measuredGraphR τ x) diskMeasure ∧
    Integrable (fun x=>radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x) diskMeasure := by
  have A:=actual_radial_affine_area_work_integrable S.temporal_source_affine G
  have B:=actual_radial_affine_state_work_integrable S.temporal_source_affine G
  constructor
  · apply A.congr
    filter_upwards [ae_actual_depth] with x X
    rw [S.temporal_current_tail (Ioo_subset_Icc_self X)]
  · apply B.neg.congr
    filter_upwards [] with x
    change -(-radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x)=_
    ring

theorem SmallActualCovariantRadialSolution.temporal_all_test_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {τ : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph τ):
    (∫x,S.Jt x.1*measuredGraphR τ x ∂diskMeasure)=
      ∫x,radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x ∂diskMeasure := by
  have E:=actual_radial_affine_all_test_weak_equation S.temporal_source_affine G
  have A:(fun x:ℝ×ℝ=>radialAffineStateCurrent 1 (fun s=> -radialClosedHeightExtension Ft s) x.1*measuredGraphR τ x)=ᵐ[diskMeasure]
      fun x=>S.Jt x.1*measuredGraphR τ x:=by
    filter_upwards [ae_actual_depth] with x X
    rw [S.temporal_current_tail (Ioo_subset_Icc_self X)]
  rw [integral_congr_ae A,one_mul] at E
  have B:(fun x:ℝ×ℝ=> -radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x)=
      fun x=> -(radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x):=by funext x;ring
  rw [B,integral_neg] at E
  linarith only [E]

theorem SmallActualCovariantRadialSolution.spatial_scaled_slope {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    spatialGraphScaledSlopeBound S.spatialGraph (1/64) := by
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨P,Q,_,_⟩:=S.physical_jets X x.2
  unfold measuredGraphR measuredGraphA
  rw [P,Q,(S.height_derivatives X).1.deriv]
  have X0:=Ioo_subset_Icc_self X
  have B:|radialClosedHeightExtension S.spaceSlope x.1|≤x.1^2/8:=by
    rw [radial_closed_height_extension_eq _ X0]
    exact (S.actual_slope_bounds ⟨x.1,X0⟩).1
  have E:(radialClosedHeightExtension S.spaceSlope x.1)^2≤(x.1^2/8)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) B 2
  have A0:0<ang x.1:=ang_pos X
  have A1:ang x.1≤1:=by unfold ang;linarith only [sq_nonneg x.1]
  have X4:x.1^4≤1:=by simpa using pow_le_pow_left₀ X.1.le X.2.le 4
  unfold K
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero]
  nlinarith only [mul_le_mul A1 E (sq_nonneg (radialClosedHeightExtension S.spaceSlope x.1)) zero_le_one,X4]

def physicalRadialTimeNegativeScore (Ft : RadialClosedHeight) (h τ : ℝ→ℝ→ℝ):ℝ:=
  (∫x,measuredTemporalPhysicalLoss h τ x ∂diskMeasure)-
    ∫x,radialClosedHeightExtension Ft x.1*measuredGraphHeight τ x ∂diskMeasure

theorem SmallActualCovariantRadialSolution.actual_temporal_maximum {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {τ : ℝ→ℝ→ℝ}
    (G : PhysicalFiniteGraph τ) (V : temporalGraphSpacelike S.spatialGraph τ):
    physicalRadialTimeNegativeScore Ft S.spatialGraph S.temporalGraph≤
      physicalRadialTimeNegativeScore Ft S.spatialGraph τ := by
  obtain ⟨H,A,_,_⟩:=S.finite_graphs
  have V0:temporalGraphSpacelike S.spatialGraph S.temporalGraph:=by
    filter_upwards [ae_actual_depth] with x X
    exact (S.strict_physical_spacelike X x.2).le
  have I:=actual_measured_temporal_loss_integrable H G (by norm_num) S.spatial_scaled_slope V
  have I0:=actual_measured_temporal_loss_integrable H A (by norm_num) S.spatial_scaled_slope V0
  obtain ⟨J,_⟩:=S.time_work_integrable G
  obtain ⟨J0,_⟩:=S.time_work_integrable A
  have E:∀ᵐx ∂diskMeasure,S.Jt x.1*measuredGraphR τ x-S.Jt x.1*measuredGraphR S.temporalGraph x≤
      measuredTemporalPhysicalLoss S.spatialGraph τ x-measuredTemporalPhysicalLoss S.spatialGraph S.temporalGraph x:=by
    filter_upwards [V,ae_actual_depth] with x R X
    obtain ⟨P,Q,A0,B⟩:=S.physical_jets X x.2
    let p:=deriv S.height x.1
    let a:=deriv S.time x.1
    have D:0<radialCovariantDet x.1 (S.height x.1) p a:=(S.actual_inverse X).1
    have Jt:radialCovariantTemporalCurrent x.1 (S.height x.1) p a=S.Jt x.1:=(S.actual_inverse X).2.2
    unfold measuredGraphR measuredGraphA measuredGraphHeight SmallActualCovariantRadialSolution.spatialGraph at R
    change 0≤determinant x.1 (S.height x.1) (graphRadial S.spatialGraph x.1 x.2)
      (graphAngular S.spatialGraph x.1 x.2) (graphRadial τ x.1 x.2) (graphAngular τ x.1 x.2) at R
    rw [P,Q] at R
    have U:=temporal_directional_momentum_support X (S.height x.1) p 0 a 0
      (graphRadial τ x.1 x.2) (graphAngular τ x.1 x.2) D R
    have U0:temporalDirectionalMomentum x.1 (S.height x.1) p 0 a 0
        (graphRadial τ x.1 x.2) (graphAngular τ x.1 x.2)=
        S.Jt x.1*(graphRadial τ x.1 x.2-a):=by
      rw [←Jt]
      unfold temporalDirectionalMomentum temporalBilinear radialCovariantTemporalCurrent radialCovariantDet minor
      ring
    rw [U0] at U
    unfold measuredTemporalPhysicalLoss measuredGraphR measuredGraphA measuredGraphHeight
    rw [P,Q,A0,B]
    change S.Jt x.1*graphRadial τ x.1 x.2-S.Jt x.1*a≤
      temporalPhysicalLoss x.1 (S.height x.1) p 0 (graphRadial τ x.1 x.2) (graphAngular τ x.1 x.2)-
      temporalPhysicalLoss x.1 (S.height x.1) p 0 a 0
    rwa [mul_sub] at U
  have L:=integral_mono_ae (J.sub J0) (I.sub I0) E
  change (∫x,S.Jt x.1*measuredGraphR τ x-S.Jt x.1*measuredGraphR S.temporalGraph x ∂diskMeasure)≤
    ∫x,measuredTemporalPhysicalLoss S.spatialGraph τ x-measuredTemporalPhysicalLoss S.spatialGraph S.temporalGraph x ∂diskMeasure at L
  rw [integral_sub J J0,integral_sub I I0,S.temporal_all_test_work G,S.temporal_all_test_work A] at L
  unfold physicalRadialTimeNegativeScore
  linarith only [L]

#print axioms SmallActualCovariantRadialSolution.actual_temporal_maximum
end AdS4CFT3.DiskQES.Covariant
