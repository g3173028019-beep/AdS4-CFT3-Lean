import AdS4CFT3.DiskQESCovariantUVUniformRadialBounds

/-! # Actual coupled normalizable boundary coefficient sum rules

The genuine regular radial momentum Taylor limits are
uniformly dominated on the full compact angular circle.
Dominated convergence therefore identifies the actual
circular UV flux limits with the angular integrals of
the normalizable radial second jets. Combining them with
the already proved coupled whole-radius Euler flux laws
gives the true integrated boundary coefficient identities,
including the additional finite positive spatial redshift
height source. No interchange of a pointwise limit and
angular integration is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_covariant_circular_uv_dominated {J : ℝ×ℝ→ℝ} {g : ℝ→ℝ} {δ C : ℝ}
    (δ0 : 0<δ) (C0 : 0≤C)
    (CJ : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt J x)
    (B : ∀t∈Ioo (0:ℝ) δ,∀φ∈Icc (0:ℝ) (2*π),|J (t,φ)|≤C)
    (L : ∀φ∈Ioo (0:ℝ) (2*π),Tendsto (fun t=>J (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 (g φ))):
    Tendsto (prescribedCircularMean J) (𝓝[>] (0:ℝ))
      (𝓝 ((∫φ in (0:ℝ)..2*π,g φ)/(2*π))) := by
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun t φ:ℝ=>J (t,φ)
  have C1 (t:ℝ) (T:t∈Ioo (0:ℝ) 1):Continuous (f t):=by
    rw [continuous_iff_continuousAt]
    intro φ
    exact (CJ (t,φ) T).comp' (f:=fun η:ℝ=>(t,η)) (continuous_const.prodMk continuous_id).continuousAt
  have G:∀ᵐφ ∂μ,φ∈Ioo (0:ℝ) (2*π):=by
    change ∀ᵐφ ∂volume.restrict (Ioc (0:ℝ) (2*π)),φ∈Ioo (0:ℝ) (2*π)
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have E:Tendsto (fun t=>∫φ,f t φ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫φ,g φ ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (fun _=>C)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
      exact (C1 t T).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT δ0] with t T
      filter_upwards [G] with φ X
      simpa only [Real.norm_eq_abs] using B t T φ (Ioo_subset_Icc_self X)
    · unfold μ;exact integrable_const _
    · filter_upwards [G] with φ X
      exact L φ X
  have E0:(fun t=> (∫φ,f t φ ∂μ)/(2*π))=prescribedCircularMean J:=by
    funext t;unfold μ f prescribedCircularMean
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have E1:(∫φ,g φ ∂μ)=∫φ in (0:ℝ)..2*π,g φ:=by
    unfold μ;rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have D:=E.div_const (2*π)
  rw [E0,E1] at D
  exact D

theorem actual_covariant_two_normal_mean_uv_readouts {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    (ZP : ∀φ,compactChartPartialR P (0,φ)=0) (ZR : ∀φ,compactChartPartialR R (0,φ)=0):
    Tendsto (prescribedCircularMean (regularSpatialMomentumR H P Q R A)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>P (t,φ)) 0/2)/(2*π))) ∧
    Tendsto (prescribedCircularMean (regularTemporalMomentumR H P Q R A)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)/(2*π))) := by
  obtain ⟨δ,δ0,C,C0,B⟩:=actual_regular_covariant_uv_radial_uniform_bound H0 M ZP ZR
  exact ⟨actual_covariant_circular_uv_dominated δ0 C0
      (fun _ X=>(regular_covariant_spatial_currents_contDiffAt M X).1.continuousAt)
      (fun t T φ V=>(B t T φ V).1)
      (fun φ V=>(actual_covariant_physical_radial_uv_readout H0 M V (ZP φ) (ZR φ)).1),
    actual_covariant_circular_uv_dominated δ0 C0
      (fun _ X=>(regular_temporal_chart_momenta_contDiffAt M X).1.continuousAt)
      (fun t T φ V=>(B t T φ V).2)
      (fun φ V=>(actual_covariant_physical_radial_uv_readout H0 M V (ZP φ) (ZR φ)).2)⟩

theorem actual_covariant_coupled_normalizable_uv_sum_rules {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w):
    (∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>P (t,φ)) 0/2)=
       -((∫x,regularSpatialHeightForce H P Q R A x ∂diskMeasure)+epsS*(∫x,Fs x ∂diskMeasure)) ∧
    (∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)=epsT*(∫x,Ft x ∂diskMeasure) := by
  have A:=fun φ X=>actual_covariant_coupled_normalizable_radial_jets S P0 u U M CS CT PS PT epsS epsT LS LT (φ:=φ) X
  have ZP:=regular_periodic_radial_rim_jet_zero_all (M.spatialRadialSmooth.of_le (by decide)) M.spatialRadialPeriodic
    (fun φ X=>(A φ X).1)
  have ZR:=regular_periodic_radial_rim_jet_zero_all (M.temporalRadialSmooth.of_le (by decide)) M.temporalRadialPeriodic
    (fun φ X=>(A φ X).2)
  obtain ⟨P1,R1⟩:=actual_covariant_two_normal_mean_uv_readouts S.shape M ZP ZR
  obtain ⟨P2,R2⟩:=actual_regular_covariant_coupled_uv_flux_sum_rules S P0 u U M CS CT PS PT epsS epsT LS LT
  constructor
  · have E:=tendsto_nhds_unique P1 P2
    field_simp [ne_of_gt two_pi_pos] at E
    exact E
  · have E:=tendsto_nhds_unique R1 R2
    field_simp [ne_of_gt two_pi_pos] at E
    exact E

#print axioms actual_covariant_coupled_normalizable_uv_sum_rules
end AdS4CFT3.DiskQES.Covariant
