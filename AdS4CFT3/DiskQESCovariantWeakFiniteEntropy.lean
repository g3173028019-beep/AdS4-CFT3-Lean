import AdS4CFT3.DiskQESCovariantWeakTemporalPhysicalCutoff
import AdS4CFT3.DiskQESAngularWeakAffineEntropyLimit

/-! # Actual two-normal weak finite entropy from the real physical cutoff

The static physical area finite part and fixed-spatial weak
temporal loss combine into the actual covariant finite
entropy with independent prescribed affine spatial and temporal
state work. The full moving physical-z cutoff is removed here,
including the true static divergent coefficient; the temporal
term is not merely a relative-area formal label. This supports
comparison across distinct spatial competitors after temporal
optimization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def actualWeakCovariantFinitePart {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2)
    (u : periodicPhysicalClosure H P):ℝ:=
  -2*π+actualAffineShapeEntropy Fs h 1-actualWeakTemporalNegativeScore H P Ft 1 u

def actualWeakCovariantRegulatedScore {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2)
    (u : periodicPhysicalClosure H P) (p : ℝ):ℝ:=
  weakTemporalCovariantCutArea p h u.1-2*π/p+affineSourceValue Fs h+
    inner ℝ Ft (periodicHeightOperator H P u)

theorem actual_weak_covariant_finite_entropy_limit {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P : CirclePeriodicGraph h)
    (Fs : ℝ×ℝ→ℝ) (Ft : DiskGradientL2)
    (u : periodicPhysicalClosure S.shape P) (U : u∈periodicTemporalDomain S.shape P):
    Tendsto (actualWeakCovariantRegulatedScore S.shape P Fs Ft u) (𝓝[>] (0:ℝ))
      (𝓝 (actualWeakCovariantFinitePart S.shape P Fs Ft u)) := by
  have L:=actual_affine_general_graph_cutoff Fs S.shape (eps:=(1:ℝ)) zero_lt_one
  have M:=actual_fixed_spatial_weak_temporal_physical_cutoff S (u:=u.1) U
  have N:=(L.add M).add_const (inner ℝ Ft (periodicHeightOperator S.shape P u))
  have E:-2*π/(1:ℝ)+actualAffineShapeEntropy Fs h 1+(-actualWeakTemporalLoss h u.1)+
    inner ℝ Ft (periodicHeightOperator S.shape P u)=actualWeakCovariantFinitePart S.shape P Fs Ft u:=by
    unfold actualWeakCovariantFinitePart actualWeakTemporalNegativeScore
    ring
  rw [E] at N
  apply N.congr
  intro p
  unfold actualWeakCovariantRegulatedScore actualAffinePhysicalEntropy
  ring

#print axioms actual_weak_covariant_finite_entropy_limit
end AdS4CFT3.DiskQES.Covariant
