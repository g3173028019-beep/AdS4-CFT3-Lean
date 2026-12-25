import AdS4CFT3.DiskQESCovariantRadialJacobiClosedModeHeight

/-! # Exact zero-mode UV flux readout from the true axis tail

The derived vanishing axis flux and actual integral
normal equations yield both boundary fluxes as minus the
full observed radial source integrals. The temporal
zero-mode has no height-force term; the spatial readout
retains the true redshift-coupled state force.
This is a finite physical UV momentum readout for
arbitrary measured L² sources, not a formal unsupported
asymptotic expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem actual_axis_tail_rim_limit {G:ℝ→ℝ} (I:IntervalIntegrable G volume 0 1):
    Tendsto (fun t=> -(∫x in t..1,G x)) (𝓝[>] (0:ℝ)) (𝓝 (-(∫x in (0:ℝ)..1,G x))) := by
  have C:ContinuousOn (fun t=>∫x in (0:ℝ)..t,G x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I (a:=(0:ℝ)) left_mem_uIcc
  have L0:Tendsto (fun t=>∫x in (0:ℝ)..t,G x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have J:=C 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
    have K:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] (0:ℝ):=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    simpa only [intervalIntegral.integral_same] using J.mono_left K
  have T:=L0.sub_const (∫x in (0:ℝ)..1,G x)
  rw [zero_sub] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t X
  have E:=intervalIntegral.integral_add_adjacent_intervals
    (I.mono_set (by rw [uIcc_of_le X.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right X.2.le))
    (I.mono_set (by rw [uIcc_of_le X.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left X.1.le))
  linarith only [E]

theorem SmallActualCovariantRadialSolution.zero_mode_actual_uv_flux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in (0:ℝ)..1,S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t))) ∧
    Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in (0:ℝ)..1,weakPointwiseCosMoment J 0 β t))) := by
  letI:IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)):=by infer_instance
  obtain ⟨_,_,P,Q⟩:=S.zero_mode_axis_flux_tails u F J E β V W
  have GI:MemLp (fun t=>S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t) 2
      (volume.restrict (Ioo (0:ℝ) 1)):=(S.zero_mode_rhs_memLp u F J β).1
  have JI:=actual_cos_moment_memLp (Lp.memLp J) 0 β
  have IG:IntervalIntegrable (fun t=>S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (GI.integrable (by norm_num))
  have IJ:IntervalIntegrable (weakPointwiseCosMoment J 0 β) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (JI.integrable (by norm_num))
  constructor
  · apply (actual_axis_tail_rim_limit IG).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    exact (P t T).symm
  · apply (actual_axis_tail_rim_limit IJ).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    exact (Q t T).symm

#print axioms SmallActualCovariantRadialSolution.zero_mode_actual_uv_flux
end AdS4CFT3.DiskQES.Covariant
