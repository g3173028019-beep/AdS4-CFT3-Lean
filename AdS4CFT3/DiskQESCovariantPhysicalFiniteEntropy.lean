import AdS4CFT3.DiskQESCovariantWeakFiniteEntropy
import AdS4CFT3.DiskQESCovariantActualTemporalGraphMaximum

/-! # Literal physical two-normal entropy equals its complete weak value

Every admissible actual periodic temporal graph is represented
in the spatial-reference completed domain. Its true physical-z
regulated covariant area with both supplied affine state works
converges to the exact finite entropy, with the same spatial
counterterm and no dependence on a false spatial temporal
reference. This also identifies finite entropy of the actual
fixed-time graph when the spatial graph is varied.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def actualPhysicalCovariantFinitePart {τ : ℝ→ℝ→ℝ}
    (h : ℝ→ℝ→ℝ) (G : PhysicalFiniteGraph τ) (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2):ℝ:=
  -2*π+actualAffineShapeEntropy Fs h 1-physicalTemporalNegativeScore h G Ft 1

def actualPhysicalCovariantRegulatedScore {τ : ℝ→ℝ→ℝ}
    (h : ℝ→ℝ→ℝ) (G : PhysicalFiniteGraph τ) (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2) (p : ℝ):ℝ:=
  measuredTemporalCovariantCutArea p h τ-2*π/p+affineSourceValue Fs h+
    inner ℝ Ft (diskPhysicalHeightL2 G)

theorem actual_physical_covariant_finite_part_rep {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph τ) (Q : CirclePeriodicGraph τ)
    (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2):
    actualWeakCovariantFinitePart H P Fs Ft
      ⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩=
      actualPhysicalCovariantFinitePart h G Fs Ft := by
  unfold actualWeakCovariantFinitePart actualPhysicalCovariantFinitePart
  rw [actual_temporal_physical_graph_score_rep H P G Q]

theorem actual_physical_covariant_regulated_score_rep {h τ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph τ) (Q : CirclePeriodicGraph τ)
    (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2) (p : ℝ):
    actualWeakCovariantRegulatedScore H P Fs Ft
      ⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩ p=
      actualPhysicalCovariantRegulatedScore h G Fs Ft p := by
  unfold actualWeakCovariantRegulatedScore actualPhysicalCovariantRegulatedScore
  rw [actual_temporal_physical_graph_cut_area_eq_weak G,periodic_height_operator_actual H P G Q]

theorem actual_physical_covariant_finite_entropy_limit {h τ : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph τ) (Q : CirclePeriodicGraph τ)
    (V : temporalGraphSpacelike h τ) (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2):
    Tendsto (actualPhysicalCovariantRegulatedScore h G Fs Ft) (𝓝[>] (0:ℝ))
      (𝓝 (actualPhysicalCovariantFinitePart h G Fs Ft)) := by
  let u:periodicPhysicalClosure S.shape P:=⟨diskEnergyVector G,periodic_gradient_mem S.shape P G Q⟩
  have U:u∈periodicTemporalDomain S.shape P:=actual_temporal_physical_graph_as_weak_feasible S.shape P G Q V
  have E:=actual_weak_covariant_finite_entropy_limit S P Fs Ft u U
  rw [show actualWeakCovariantFinitePart S.shape P Fs Ft u=actualPhysicalCovariantFinitePart h G Fs Ft from
    actual_physical_covariant_finite_part_rep S.shape P G Q Fs Ft] at E
  apply E.congr
  intro p
  exact actual_physical_covariant_regulated_score_rep S.shape P G Q Fs Ft p

#print axioms actual_physical_covariant_finite_entropy_limit
end AdS4CFT3.DiskQES.Covariant
