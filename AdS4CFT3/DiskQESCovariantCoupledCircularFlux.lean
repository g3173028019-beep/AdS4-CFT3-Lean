import AdS4CFT3.DiskQESCovariantCircularFluxTail
import AdS4CFT3.DiskQESCovariantCoupledNormalEuler

/-! # Coupled spatial/time circular flux and integrated UV source laws

For the actual conditional regular covariant saddle the
spatial divergence includes the genuine positive explicit
redshift height force, whose integral is finite by optimal
temporal scale work. The actual temporal divergence has
the prescribed opposite sign. Finite-energy axial traces
remove both integration constants; the two full circular
radial fluxes are exact negative tail primitives of their
actual respective sources. Their UV limits therefore obey
a coupled nonperturbative integrated sum rule. The spatial
shift is nonnegative and explicitly bounded by the temporal
state work. No arbitrary state's shape derivative is inferred.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def covariantSpatialEulerSource (H P Q R A Fs : ℝ×ℝ→ℝ) (eps : ℝ) (x:ℝ×ℝ):ℝ:=
  regularSpatialHeightForce H P Q R A x+eps*Fs x

def covariantTemporalLossEulerSource (Ft : ℝ×ℝ→ℝ) (eps : ℝ) (x:ℝ×ℝ):ℝ:=
  -eps*Ft x

theorem actual_regular_covariant_spatial_source_integrable {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (F : DiskGradientL2) (epsT : ℝ)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 F epsT u≤actualWeakTemporalNegativeScore S.shape P0 F epsT w)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs : ℝ×ℝ→ℝ} (CS : Continuous Fs) (epsS : ℝ):
    Integrable (covariantSpatialEulerSource H P Q R A Fs epsS) diskMeasure := by
  have L:Integrable (regularSpatialHeightForce H P Q R A) diskMeasure:=
    (actual_regular_covariant_height_force_integrable_bound S P0 F epsT u U LT M).1
  have I:Integrable Fs diskMeasure:=(actual_prescribed_continuous_source_disk_memLp CS).integrable (by norm_num)
  exact L.add (I.const_mul epsS)

theorem actual_regular_covariant_source_local_regular {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A Fs Ft : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft) (epsS epsT : ℝ)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 2 (covariantSpatialEulerSource H P Q R A Fs epsS) x ∧
    ContDiffAt ℝ 2 (covariantTemporalLossEulerSource Ft epsT) x :=
  ⟨((regular_covariant_spatial_currents_contDiffAt M T).2.2.of_le (by decide)).add (contDiffAt_const.mul CS.contDiffAt),
    contDiffAt_const.mul CT.contDiffAt⟩

theorem actual_regular_covariant_coupled_mean_derivatives {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (prescribedCircularMean (regularSpatialMomentumR H P Q R A))
      (prescribedCircularMean (covariantSpatialEulerSource H P Q R A Fs epsS) t) t ∧
    HasDerivAt (prescribedCircularMean (regularTemporalMomentumR H P Q R A))
      (prescribedCircularMean (covariantTemporalLossEulerSource Ft epsT) t) t := by
  obtain ⟨_,PS0,_⟩:=regular_covariant_spatial_currents_periodic M
  obtain ⟨_,PT0⟩:=regular_temporal_chart_momenta_periodic M
  constructor
  · apply actual_covariant_circular_divergence
      (fun _ X=>(regular_covariant_spatial_currents_contDiffAt M X).1)
      (fun _ X=>(regular_covariant_spatial_currents_contDiffAt M X).2.1)
      (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).1.continuousAt)
      PS0 T
    intro φ Pφ
    exact (actual_regular_covariant_coupled_normal_euler S P0 u U M CS CT PS PT epsS epsT LS LT T Pφ).1
  · apply actual_covariant_circular_divergence
      (fun _ X=>(regular_temporal_chart_momenta_contDiffAt M X).1)
      (fun _ X=>(regular_temporal_chart_momenta_contDiffAt M X).2)
      (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).2.continuousAt)
      PT0 T
    intro φ Pφ
    exact (actual_regular_covariant_coupled_normal_euler S P0 u U M CS CT PS PT epsS epsT LS LT T Pφ).2

theorem actual_regular_covariant_coupled_circular_flux_laws {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    prescribedCircularMean (regularSpatialMomentumR H P Q R A) t=
      -(∫s in t..1,prescribedCircularMean (covariantSpatialEulerSource H P Q R A Fs epsS) s) ∧
    prescribedCircularMean (regularTemporalMomentumR H P Q R A) t=
      -(∫s in t..1,prescribedCircularMean (covariantTemporalLossEulerSource Ft epsT) s) := by
  have I0:=actual_regular_covariant_spatial_source_integrable S P0 u U (actualPrescribedContinuousStateForce CT.continuous)
    epsT LT M CS.continuous epsS
  have I1:Integrable (covariantTemporalLossEulerSource Ft epsT) diskMeasure:=
    ((actual_prescribed_continuous_source_disk_memLp CT.continuous).integrable (by norm_num)).const_mul (-epsT)
  obtain ⟨A0,A1⟩:=actual_regular_covariant_circular_axis_flux_zero S.shape M
  have D:=fun t T=>actual_regular_covariant_coupled_mean_derivatives S P0 u U M CS CT PS PT epsS epsT LS LT (t:=t) T
  exact ⟨actual_covariant_circular_tail_law I0 (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).1)
    (fun t T=>(D t T).1) A0 T,
    actual_covariant_circular_tail_law I1 (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).2)
      (fun t T=>(D t T).2) A1 T⟩

theorem actual_regular_covariant_coupled_uv_flux_sum_rules {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w):
    Tendsto (prescribedCircularMean (regularSpatialMomentumR H P Q R A)) (𝓝[>] (0:ℝ))
      (𝓝 (-((∫x,regularSpatialHeightForce H P Q R A x ∂diskMeasure)+epsS*(∫x,Fs x ∂diskMeasure))/(2*π))) ∧
    Tendsto (prescribedCircularMean (regularTemporalMomentumR H P Q R A)) (𝓝[>] (0:ℝ))
      (𝓝 (epsT*(∫x,Ft x ∂diskMeasure)/(2*π))) := by
  have I0:=actual_regular_covariant_spatial_source_integrable S P0 u U (actualPrescribedContinuousStateForce CT.continuous)
    epsT LT M CS.continuous epsS
  have I1:Integrable (covariantTemporalLossEulerSource Ft epsT) diskMeasure:=
    ((actual_prescribed_continuous_source_disk_memLp CT.continuous).integrable (by norm_num)).const_mul (-epsT)
  obtain ⟨A0,A1⟩:=actual_regular_covariant_circular_axis_flux_zero S.shape M
  have D:=fun t T=>actual_regular_covariant_coupled_mean_derivatives S P0 u U M CS CT PS PT epsS epsT LS LT (t:=t) T
  have E0:=actual_covariant_circular_uv_flux_limit I0 (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).1)
    (fun t T=>(D t T).1) A0
  have E1:=actual_covariant_circular_uv_flux_limit I1 (fun _ X=>(actual_regular_covariant_source_local_regular M CS CT epsS epsT X).2)
    (fun t T=>(D t T).2) A1
  have I2:Integrable (regularSpatialHeightForce H P Q R A) diskMeasure:=
    (actual_regular_covariant_height_force_integrable_bound S P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u U LT M).1
  have I3:Integrable Fs diskMeasure:=(actual_prescribed_continuous_source_disk_memLp CS.continuous).integrable (by norm_num)
  unfold covariantSpatialEulerSource at E0
  rw [integral_add I2 (I3.const_mul epsS),integral_const_mul] at E0
  unfold covariantTemporalLossEulerSource at E1
  rw [integral_const_mul,neg_mul,neg_neg] at E1
  exact ⟨E0,E1⟩

#print axioms actual_regular_covariant_coupled_uv_flux_sum_rules
end AdS4CFT3.DiskQES.Covariant
