import AdS4CFT3.DiskQESCovariantRegularTemporalChartModel
import AdS4CFT3.DiskQESCovariantRegularLocalDivergence

/-! # Actual conditional strong temporal normal Euler equation

At the true fixed-spatial weak temporal optimum, under the
explicit solution-specific regular chart representatives
and positive interior causal determinant, every literal C²
compact periodic chart test is an admissible small two-sided
variation. The actual weak equation, genuine Green formula
and nonnegative residual argument give the strong temporal
Euler equation. The momenta are the positive loss momenta,
so div J=-εF (the Lorentzian area momenta have the opposite
sign). No unproved regularity or coupled saddle existence
is inferred from this conditional result.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem actual_regular_fixed_spatial_temporal_weak_balance {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (CF : Continuous F) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (M : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CF) eps u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CF) eps w)
    {H P Q R A : ℝ×ℝ→ℝ} (G : RegularTemporalChartModel h u.1 H P Q R A)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (Pψ : CirclePeriodicGraph (compactChartGraph ψ))
    {a b : ℝ} (A0 : 0<a) (B0 : b<1) (AB : a≤b)
    (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    (∫x,regularTemporalMomentumR H P Q R A x*compactChartPartialR ψ x+
      regularTemporalMomentumA H P Q R A x*compactChartPartialA ψ x ∂diskMeasure)=∫x,eps*F x*ψ x ∂diskMeasure := by
  obtain ⟨δ,δ0,D⟩:=regular_temporal_chart_collar_gap G A0 B0 AB
  have W:=(actual_fixed_spatial_temporal_compact_chart_weak_euler S P0 CF eps u U M C Pψ A0 B0 δ0 Z D).2
  obtain ⟨R0,A1⟩:=regular_temporal_chart_momenta_rep G
  have E:(fun x=>weakTemporalPhysicalMomentumR h u.1 x*compactChartPartialR ψ x+
      weakTemporalPhysicalMomentumA h u.1 x*compactChartPartialA ψ x)=ᵐ[diskMeasure]
    fun x=>regularTemporalMomentumR H P Q R A x*compactChartPartialR ψ x+
      regularTemporalMomentumA H P Q R A x*compactChartPartialA ψ x:=by
    filter_upwards [R0,A1] with x X Y
    rw [X,Y]
  rw [integral_congr_ae E] at W
  exact W

theorem actual_regular_fixed_spatial_temporal_strong_euler {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (CF : ContDiff ℝ 2 F) (PF : CirclePeriodicGraph (compactChartGraph F)) (eps : ℝ)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (M : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CF.continuous) eps u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CF.continuous) eps w)
    {H P Q R A : ℝ×ℝ→ℝ} (G : RegularTemporalChartModel h u.1 H P Q R A)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (V : φ∈Ioo (0:ℝ) (2*π)):
    deriv (fun s=>regularTemporalMomentumR H P Q R A (s,φ)) t+
      deriv (fun η=>regularTemporalMomentumA H P Q R A (t,η)) φ= -eps*F (t,φ) := by
  obtain ⟨PJ,PK⟩:=regular_temporal_chart_momenta_periodic G
  have C:ContDiff ℝ 2 (fun x=>eps*F x):=contDiff_const.mul CF
  have P1:CirclePeriodicGraph (compactChartGraph (fun x=>eps*F x)):=by
    intro t φ
    change eps*F (t,φ+2*π)=eps*F (t,φ)
    rw [show F (t,φ+2*π)=F (t,φ) from PF t φ]
  have E:=actual_covariant_local_distribution_strong (fun x T=>(regular_temporal_chart_momenta_contDiffAt G T).1)
    (fun x T=>(regular_temporal_chart_momenta_contDiffAt G T).2) (fun _ _=>C.contDiffAt) PJ PK P1
    (fun ψ Cψ Pψ a b A0 B0 AB Z=>actual_regular_fixed_spatial_temporal_weak_balance S P0 CF.continuous eps u U M G Cψ Pψ A0 B0 AB Z) T V
  linarith only [E]

#print axioms actual_regular_fixed_spatial_temporal_strong_euler
end AdS4CFT3.DiskQES.Covariant
