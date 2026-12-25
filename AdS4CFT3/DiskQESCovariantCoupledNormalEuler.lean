import AdS4CFT3.DiskQESCovariantLocalSpatialSaddle
import AdS4CFT3.DiskQESCovariantRegularTemporalStrongEuler

/-! # Actual local coupled normal Euler equations for a covariant saddle

If a genuine regular spacelike two-normal shape is a local
spatial-line minimum of covariant area plus supplied affine
spatial-state work, and the same shape realizes the actual
fixed-spatial weak temporal maximum with supplied temporal
state work, both literal nonlinear normal equations hold.
The spatial divergence has the positive explicit redshift
height source αQ/(t²√D), plus the prescribed state source;
the positive temporal loss divergence carries the opposite
state-work sign. This characterizes necessary local dynamics
of a coupled saddle, not global HRT or arbitrary quantum
entropy saddle existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_regular_covariant_spatial_strong_euler {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert} (U : u∈weakTemporalSpacelikeDomain h)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {F : ℝ×ℝ→ℝ} (CF : ContDiff ℝ 2 F) (PF : CirclePeriodicGraph (compactChartGraph F)) (eps : ℝ)
    (L : ActualCovariantLocalSpatialMinimum h u F eps)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (V : φ∈Ioo (0:ℝ) (2*π)):
    deriv (fun s=>regularSpatialMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularSpatialMomentumA H P Q R A (t,η)) φ=
      regularSpatialHeightForce H P Q R A (t,φ)+eps*F (t,φ) := by
  obtain ⟨PJ,PK,PS⟩:=regular_covariant_spatial_currents_periodic M
  let G:=fun x=> -(regularSpatialHeightForce H P Q R A x+eps*F x)
  have CG:∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 G x:=by
    intro x X
    have E:ContDiffAt ℝ 2 (regularSpatialHeightForce H P Q R A) x:=
      ((regular_covariant_spatial_currents_contDiffAt M X).2.2.of_le (by decide))
    exact (E.add (contDiffAt_const.mul CF.contDiffAt)).neg
  have PG:CirclePeriodicGraph (compactChartGraph G):=by
    intro t φ
    unfold G
    change -(regularSpatialHeightForce H P Q R A (t,φ+2*π)+eps*F (t,φ+2*π))=
      -(regularSpatialHeightForce H P Q R A (t,φ)+eps*F (t,φ))
    rw [show regularSpatialHeightForce H P Q R A (t,φ+2*π)=regularSpatialHeightForce H P Q R A (t,φ) from PS t φ,
      show F (t,φ+2*π)=F (t,φ) from PF t φ]
  have E:=actual_covariant_local_distribution_strong
    (fun x X=>(regular_covariant_spatial_currents_contDiffAt M X).1)
    (fun x X=>(regular_covariant_spatial_currents_contDiffAt M X).2.1) CG PJ PK PG
    (fun ψ Cψ Pψ a b A0 B0 AB Z=>actual_regular_covariant_spatial_weak_balance S U M CF eps L Cψ Pψ A0 B0 AB Z) T V
  unfold G at E
  simpa only [neg_neg] using E

theorem actual_regular_covariant_coupled_normal_euler {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u.1 H P Q R A)
    {Fs Ft : ℝ×ℝ→ℝ} (CS : ContDiff ℝ 2 Fs) (CT : ContDiff ℝ 2 Ft)
    (PS : CirclePeriodicGraph (compactChartGraph Fs)) (PT : CirclePeriodicGraph (compactChartGraph Ft))
    (epsS epsT : ℝ)
    (LS : ActualCovariantLocalSpatialMinimum h u.1 Fs epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (V : φ∈Ioo (0:ℝ) (2*π)):
    (deriv (fun s=>regularSpatialMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularSpatialMomentumA H P Q R A (t,η)) φ=
      regularSpatialHeightForce H P Q R A (t,φ)+epsS*Fs (t,φ)) ∧
    (deriv (fun s=>regularTemporalMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularTemporalMomentumA H P Q R A (t,η)) φ= -epsT*Ft (t,φ)) :=
  ⟨actual_regular_covariant_spatial_strong_euler S U M CS PS epsS LS T V,
    actual_regular_fixed_spatial_temporal_strong_euler S P0 CT PT epsT u U LT M T V⟩

#print axioms actual_regular_covariant_coupled_normal_euler
end AdS4CFT3.DiskQES.Covariant
