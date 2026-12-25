import AdS4CFT3.DiskQESCovariantRadialSmallTimeMaximum
import AdS4CFT3.DiskQESAngularRadialDualCurrentCertificate
import AdS4CFT3.DiskQESCovariantActualTemporalGraphMaximum

/-! # True complete physical temporal maximum for the constructed radial solution

The actual time current has the same L² dual representatives
as the previously verified radial affine source certificate,
with the sign reversed for temporal loss. This identity
transports the true work balance to every element of the
completed physical periodic gradient class, without assuming
density by feasible (spacelike) smooth competitors. The exact
temporal supporting inequality proves the optimum attained
in the original completed physical domain.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.weak_time_momentum_pair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v : DiskEnergyHilbert):
    let u:=diskEnergyVector S.finite_graphs.2.1
    let j:=radialAffinePhysicalDualCurrent S.temporal_source_affine
    weakTemporalDirectionalMomentum S.spatialGraph u v=ᵐ[diskMeasure]
      (fun x=>j 0 x*(v-u) 0 x+j 1 x*(v-u) 1 x) := by
  dsimp only
  let u:=diskEnergyVector S.finite_graphs.2.1
  let j:=radialAffinePhysicalDualCurrent S.temporal_source_affine
  obtain ⟨J0,J1⟩:=actual_radial_affine_dual_current_representatives S.temporal_source_affine
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives S.finite_graphs.2.1
  filter_upwards [J0,J1,R,A,Lp.coeFn_sub (v 0) (u 0),ae_actual_depth] with x C0 C1 R0 A0 V0 X
  obtain ⟨P,Q,B,D⟩:=S.physical_jets X x.2
  let p:=deriv S.height x.1
  let a:=deriv S.time x.1
  have H0:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<sqrt (radialWeight x.1):=sqrt_pos.mpr H0
  have Jt:radialCovariantTemporalCurrent x.1 (S.height x.1) p a=S.Jt x.1:=(S.actual_inverse X).2.2
  have Jt0:S.Jt x.1=radialAffineStateCurrent 1 (fun s=> -radialClosedHeightExtension Ft s) x.1:=
    S.temporal_current_tail (Ioo_subset_Icc_self X)
  have E:weakUnweightedR u x=a:=by rw [R0];exact B
  have E0:weakUnweightedA u x=0:=by rw [A0];exact D
  have E1:(u 0 x)/sqrt (radialWeight x.1)=a:=E
  have E2:(v 0 x-u 0 x)/sqrt (radialWeight x.1)=weakUnweightedR v x-a:=by
    rw [sub_div,E1]
    rfl
  change weakTemporalDirectionalMomentum S.spatialGraph u v x=
    j 0 x*((v-u) 0) x+j 1 x*((v-u) 1) x
  rw [show j 0 x=radialAffineStateCurrent 1 (fun s=> -radialClosedHeightExtension Ft s) x.1/
      sqrt (radialWeight x.1) from C0,show j 1 x=0 from C1,←Jt0,zero_mul,add_zero]
  change _=(S.Jt x.1/sqrt (radialWeight x.1))*((v 0-u 0) x)
  rw [V0,Pi.sub_apply]
  have Z:weakTemporalDirectionalMomentum S.spatialGraph u v x=
      S.Jt x.1*(weakUnweightedR v x-a):=by
    unfold weakTemporalDirectionalMomentum temporalDirectionalMomentum measuredGraphR measuredGraphA measuredGraphHeight
    rw [P,Q,E,E0,←Jt]
    change redshift (S.height x.1)*temporalBilinear x.1 p 0 a 0 (weakUnweightedR v x-a) (weakUnweightedA v x-0)/
      (x.1^2*sqrt (determinant x.1 (S.height x.1) p 0 a 0))=_
    unfold radialCovariantTemporalCurrent radialCovariantDet temporalBilinear minor
    ring
  rw [Z,←E2]
  ring

theorem SmallActualCovariantRadialSolution.complete_weak_temporal_maximum {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    ∃ (lo hi : ℝ) (Bnd:FixedSpatialTemporalBounds S.spatialGraph (1/64) lo hi),
      let P:=S.finite_graphs.2.2.1
      let u:periodicPhysicalClosure Bnd.shape P:=
        ⟨diskEnergyVector S.finite_graphs.2.1,periodic_gradient_mem Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
      u∈periodicTemporalDomain Bnd.shape P ∧
      ∀v∈periodicTemporalDomain Bnd.shape P,
        actualWeakTemporalNegativeScore Bnd.shape P (-radialAffineDiskForce S.temporal_source_affine) 1 u≤
          actualWeakTemporalNegativeScore Bnd.shape P (-radialAffineDiskForce S.temporal_source_affine) 1 v := by
  obtain ⟨lo,hi,Bnd⟩:=actual_fixed_spatial_temporal_bounds S.finite_graphs.1 (by norm_num) S.spatial_scaled_slope
  let P:=S.finite_graphs.2.2.1
  let u:periodicPhysicalClosure Bnd.shape P:=
    ⟨diskEnergyVector S.finite_graphs.2.1,periodic_gradient_mem Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2⟩
  have V:temporalGraphSpacelike S.spatialGraph S.temporalGraph:=by
    filter_upwards [ae_actual_depth] with x X
    exact (S.strict_physical_spacelike X x.2).le
  have U:u∈periodicTemporalDomain Bnd.shape P:=
    actual_temporal_physical_graph_as_weak_feasible Bnd.shape P S.finite_graphs.2.1 S.finite_graphs.2.2.2 V
  refine ⟨lo,hi,Bnd,U,?_⟩
  apply (actual_fixed_spatial_temporal_maximum_iff_feasible_momentum Bnd P _ 1 u U).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [actual_temporal_physical_graph_det_rep (h:=S.spatialGraph) S.finite_graphs.2.1,ae_actual_depth] with x X T
    rw [show weakTemporalDeterminant S.spatialGraph u.1 x=determinant x.1
      (measuredGraphHeight S.spatialGraph x) (measuredGraphR S.spatialGraph x) (measuredGraphA S.spatialGraph x)
      (measuredGraphR S.temporalGraph x) (measuredGraphA S.temporalGraph x) from X]
    exact S.strict_physical_spacelike T x.2
  · intro v V
    let j:=radialAffinePhysicalDualCurrent S.temporal_source_affine
    have E:=S.weak_time_momentum_pair v.1
    have I:=((Lp.memLp (j 0)).integrable_mul (Lp.memLp ((v.1-u.1) 0))).add
      ((Lp.memLp (j 1)).integrable_mul (Lp.memLp ((v.1-u.1) 1)))
    refine ⟨I.congr E.symm,?_⟩
    rw [integral_congr_ae E,←actual_weak_energy_pair_integral]
    have J:=actual_radial_affine_dual_certificate_any_reference Bnd.shape P S.temporal_source_affine one_pos
    have W:=J.2 (v-u)
    change inner ℝ j (v.1-u.1)+1*inner ℝ (radialAffineDiskForce S.temporal_source_affine)
      (periodicHeightOperator Bnd.shape P (v-u))=0 at W
    rw [one_mul,inner_neg_left]
    linarith only [W]

#print axioms SmallActualCovariantRadialSolution.complete_weak_temporal_maximum
end AdS4CFT3.DiskQES.Covariant
