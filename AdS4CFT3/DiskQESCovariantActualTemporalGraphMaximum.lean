import AdS4CFT3.DiskQESCovariantActualTemporalPrimitive
import AdS4CFT3.DiskQESCovariantTemporalRelativeCutoff

/-! # The regular weak temporal optimum is an actual periodic physical graph maximum

All actual physical periodic temporal graphs embed into the
completed gradient class, with exact measured covariant area,
temporal negative entropy score and state-height work. Under
the previously proved regular coupled saddle hypotheses,
the realized temporal primitive is itself one of these
actual graphs and maximizes the true fixed-spatial temporal
entropy relative to every admissible physical graph; the
result is attained, with finite physical-z-cutoff relative
area. No spatial global minimum or general HRT is inferred.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def physicalTemporalNegativeScore {τ : ℝ→ℝ→ℝ} (h : ℝ→ℝ→ℝ)
    (G : PhysicalFiniteGraph τ) (F : DiskGradientL2) (eps : ℝ):ℝ:=
  (∫x,measuredTemporalPhysicalLoss h τ x ∂diskMeasure)-eps*inner ℝ F (diskPhysicalHeightL2 G)

theorem actual_temporal_physical_graph_loss_rep {h τ : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph τ):
    weakTemporalLossDensity h (diskEnergyVector G)=ᵐ[diskMeasure] measuredTemporalPhysicalLoss h τ := by
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives G
  filter_upwards [R,A] with x X Y
  unfold weakTemporalLossDensity measuredTemporalPhysicalLoss
  rw [X,Y]

theorem actual_temporal_physical_graph_det_rep {h τ : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph τ):
    weakTemporalDeterminant h (diskEnergyVector G)=ᵐ[diskMeasure]
      (fun x=>determinant x.1 (measuredGraphHeight h x) (measuredGraphR h x) (measuredGraphA h x)
        (measuredGraphR τ x) (measuredGraphA τ x)) := by
  obtain ⟨R,A⟩:=actual_weak_temporal_graph_derivatives G
  filter_upwards [R,A] with x X Y
  unfold weakTemporalDeterminant
  rw [X,Y]

theorem actual_temporal_physical_graph_cut_area_eq_weak {h τ : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph τ) (p : ℝ):
    weakTemporalCovariantCutArea p h (diskEnergyVector G)=measuredTemporalCovariantCutArea p h τ := by
  unfold weakTemporalCovariantCutArea measuredTemporalCovariantCutArea
  have E:weakTemporalCovariantAreaDensity h (diskEnergyVector G)=ᵐ[diskMeasure] measuredTemporalCovariantAreaDensity h τ:=by
    filter_upwards [actual_temporal_physical_graph_det_rep (h:=h) G] with x X
    unfold weakTemporalCovariantAreaDensity measuredTemporalCovariantAreaDensity temporalFixedSpatialAreaDensity
    rw [X]
  exact integral_congr_ae (E.filter_mono (ae_mono Measure.restrict_le_self))

theorem actual_temporal_physical_graph_as_weak_feasible {h τ : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (G : PhysicalFiniteGraph τ)
    (Q0 : CirclePeriodicGraph τ) (V : temporalGraphSpacelike h τ):
    (⟨diskEnergyVector G,periodic_gradient_mem H0 P0 G Q0⟩:periodicPhysicalClosure H0 P0)∈periodicTemporalDomain H0 P0 := by
  change diskEnergyVector G∈weakTemporalSpacelikeDomain h
  filter_upwards [actual_temporal_physical_graph_det_rep (h:=h) G,V] with x X Y
  rwa [X]

theorem actual_temporal_physical_graph_score_rep {h τ : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h) (G : PhysicalFiniteGraph τ)
    (Q0 : CirclePeriodicGraph τ) (F : DiskGradientL2) (eps : ℝ):
    actualWeakTemporalNegativeScore H0 P0 F eps
      ⟨diskEnergyVector G,periodic_gradient_mem H0 P0 G Q0⟩=physicalTemporalNegativeScore h G F eps := by
  unfold actualWeakTemporalNegativeScore physicalTemporalNegativeScore actualWeakTemporalLoss
  rw [integral_congr_ae (actual_temporal_physical_graph_loss_rep (h:=h) G),
    periodic_height_operator_actual H0 P0 G Q0]

theorem actual_covariant_temporal_graph_max_of_realized_weak_optimum {h τ : ℝ→ℝ→ℝ}
    (H0 : PhysicalFiniteGraph h) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H0 P0)
    (G : PhysicalFiniteGraph τ) (Q0 : CirclePeriodicGraph τ) (E : diskEnergyVector G=u.1)
    (F : DiskGradientL2) (eps : ℝ)
    (O : ∀v∈periodicTemporalDomain H0 P0,
      actualWeakTemporalNegativeScore H0 P0 F eps u≤actualWeakTemporalNegativeScore H0 P0 F eps v):
    ∀g:ℝ→ℝ→ℝ,∀T:PhysicalFiniteGraph g,∀Q:CirclePeriodicGraph g,temporalGraphSpacelike h g→
      physicalTemporalNegativeScore h G F eps≤physicalTemporalNegativeScore h T F eps := by
  have U:u=(⟨diskEnergyVector G,periodic_gradient_mem H0 P0 G Q0⟩:periodicPhysicalClosure H0 P0):=Subtype.ext E.symm
  intro g T Q V
  let v:periodicPhysicalClosure H0 P0:=⟨diskEnergyVector T,periodic_gradient_mem H0 P0 T Q⟩
  have W:=O v (actual_temporal_physical_graph_as_weak_feasible H0 P0 T Q V)
  rw [U,actual_temporal_physical_graph_score_rep H0 P0 G Q0] at W
  change physicalTemporalNegativeScore h G F eps≤actualWeakTemporalNegativeScore H0 P0 F eps
      ⟨diskEnergyVector T,periodic_gradient_mem H0 P0 T Q⟩ at W
  rwa [actual_temporal_physical_graph_score_rep H0 P0 T Q] at W

theorem actual_covariant_coupled_temporal_physical_maximum {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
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
      CirclePeriodicGraph (anchoredRegularPhysicalPrimitive R) ∧
      temporalGraphSpacelike h (anchoredRegularPhysicalPrimitive R) ∧
      (∀ε:ℝ,weakTemporalCovariantCutArea ε h u.1=measuredTemporalCovariantCutArea ε h (anchoredRegularPhysicalPrimitive R)) ∧
      (∀g:ℝ→ℝ→ℝ,∀T:PhysicalFiniteGraph g,∀Q:CirclePeriodicGraph g,temporalGraphSpacelike h g→
        physicalTemporalNegativeScore h G (actualPrescribedContinuousStateForce CT.continuous) epsT≤
        physicalTemporalNegativeScore h T (actualPrescribedContinuousStateForce CT.continuous) epsT) := by
  obtain ⟨G,Q0,E,_,D⟩:=actual_covariant_coupled_temporal_graph_realization S P0 u U M CS CT PS PT epsS epsT LS LT
  refine ⟨G,Q0,?_,?_,actual_covariant_temporal_graph_max_of_realized_weak_optimum S.shape P0 u G Q0 E
    (actualPrescribedContinuousStateForce CT.continuous) epsT LT⟩
  · exact D.mono fun x X=>X.le
  · intro ε
    rw [←E,actual_temporal_physical_graph_cut_area_eq_weak G]

#print axioms actual_covariant_coupled_temporal_physical_maximum
end AdS4CFT3.DiskQES.Covariant
