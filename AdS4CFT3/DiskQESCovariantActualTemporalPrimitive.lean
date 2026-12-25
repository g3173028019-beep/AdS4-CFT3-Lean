import AdS4CFT3.DiskQESCovariantRegularClosedGradientCurl
import AdS4CFT3.DiskQESCovariantPhysicalRadialUVReadout
import AdS4CFT3.DiskQESCovariantTemporalMeasuredLoss

/-! # Actual finite-energy temporal graph realization of the regular covariant saddle

The temporal normal of the fixed-spatial maximum lives in
the completed periodic physical gradient. Under the stated
actual regular representatives and the coupled Euler
equations, its curl vanishes on the whole closed chart and
its radial first rim derivative vanishes by the normalizable
UV result. The anchored primitive is therefore a literal
periodic physical C³-cubic-rim graph with exactly the actual
temporal energy vector and height. Strict causal feasibility
and the true nonlinear determinant are inherited by this
graph; we are not asserting existence of the assumed regular
coupled saddle or arbitrary temporal regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem regular_periodic_radial_rim_jet_zero_all {R : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 1 R) (PR : CirclePeriodicGraph (compactChartGraph R))
    (Z : ∀φ∈Ioo (0:ℝ) (2*π),compactChartPartialR R (0,φ)=0):
    ∀φ,compactChartPartialR R (0,φ)=0 := by
  let f:=fun φ:ℝ=>compactChartPartialR R (0,φ)
  have F:Continuous f:=(actual_chart_partial_continuous_of_c1 CR).1.comp (continuous_const.prodMk continuous_id)
  have C:IsClosed {φ:ℝ| f φ=0}:=isClosed_eq F continuous_const
  have U:closure (Ioo (0:ℝ) (2*π))⊆{φ:ℝ|f φ=0}:=closure_minimal Z C
  rw [closure_Ioo (ne_of_lt two_pi_pos)] at U
  have P:Function.Periodic f (2*π):=fun φ=>regular_radial_partial_periodic CR PR 0 φ
  intro φ
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  exact ((P.zsmul n) φ).symm.trans (U N0)

theorem actual_covariant_temporal_regular_slope_model {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (u : periodicPhysicalClosure H0 P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A):
    RegularInversePhysicalSlopeModel u.1 R A :=
  ⟨M.temporalRadialSmooth.of_le (by decide),M.temporalAngularSmooth.of_le (by decide),
    M.temporalRadialPeriodic,M.temporalAngularPeriodic,
    fun t T φ=>actual_regular_closed_gradient_curl_closed H0 P0 u M.temporalRadialSmooth M.temporalAngularSmooth
      M.temporalRadialPeriodic M.temporalAngularPeriodic M.temporalRadialRep M.temporalAngularRep T φ,
    M.temporalRadialRep,M.temporalAngularRep⟩

theorem actual_regular_covariant_temporal_primitive_exact {h : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (u : periodicPhysicalClosure H0 P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃G : PhysicalFiniteGraph (anchoredRegularPhysicalPrimitive R),
      ∃Q0 : CirclePeriodicGraph (anchoredRegularPhysicalPrimitive R),
        diskEnergyVector G=u.1 ∧
        periodicHeightOperator H0 P0 u=diskPhysicalHeightL2 G ∧
        measuredGraphR (anchoredRegularPhysicalPrimitive R)=ᵐ[diskMeasure] R ∧
        measuredGraphA (anchoredRegularPhysicalPrimitive R)=ᵐ[diskMeasure] A := by
  let L:=actual_covariant_temporal_regular_slope_model H0 P0 u M
  let G:=actual_regular_inverse_primitive_physical_graph L (M.temporalRadialSmooth.of_le (by decide)) Z
  let Q0:=anchored_regular_primitive_periodic M.temporalRadialPeriodic
  have E:diskEnergyVector G=u.1:=actual_regular_inverse_primitive_gradient_exact L (M.temporalRadialSmooth.of_le (by decide)) Z
  have V:u=(⟨diskEnergyVector G,periodic_gradient_mem H0 P0 G Q0⟩:periodicPhysicalClosure H0 P0):=Subtype.ext E.symm
  refine ⟨G,Q0,E,?_,actual_regular_inverse_primitive_graph_derivatives L⟩
  rw [V]
  exact periodic_height_operator_actual H0 P0 G Q0

theorem actual_covariant_coupled_temporal_graph_realization {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w):
    ∃G : PhysicalFiniteGraph (anchoredRegularPhysicalPrimitive R),
      ∃Q0 : CirclePeriodicGraph (anchoredRegularPhysicalPrimitive R),
        diskEnergyVector G=u.1 ∧ periodicHeightOperator S.shape P0 u=diskPhysicalHeightL2 G ∧
        (∀ᵐx ∂diskMeasure,0<determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
          (measuredGraphR (anchoredRegularPhysicalPrimitive R) x) (measuredGraphA (anchoredRegularPhysicalPrimitive R) x)) := by
  have Z:=regular_periodic_radial_rim_jet_zero_all (M.temporalRadialSmooth.of_le (by decide)) M.temporalRadialPeriodic
    (fun φ X=>(actual_covariant_coupled_normalizable_radial_jets S P0 u U M CS CT PS PT epsS epsT LS LT X).2)
  obtain ⟨G,Q0,E,F,RG,AG⟩:=actual_regular_covariant_temporal_primitive_exact S.shape P0 u M Z
  refine ⟨G,Q0,E,F,?_⟩
  filter_upwards [RG,AG,M.heightRep,M.spatialRadialRep,M.spatialAngularRep,ae_actual_depth] with x r a h p q X
  rw [r,a,h,p,q]
  exact M.strictInterior x X

#print axioms actual_covariant_coupled_temporal_graph_realization
end AdS4CFT3.DiskQES.Covariant
