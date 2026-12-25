import AdS4CFT3.LensFischer
import AdS4CFT3.SphereAtlas
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Analytic completeness of the polynomial tower for the actual covering
normalized round quotient measure. This is a dense span theorem in Lᵖ
(1 ≤ p < ∞), in particular L². It does not postulate a self-adjoint extension
of the differential operator or independently prove pairwise orthogonality. -/
noncomputable section
namespace AdS4CFT3.LensHilbert
open MeasureTheory Gravity LensFischer LensCover
open scoped ENNReal
/-- Transfer topological properties from the constructed metric without changing
its definitionally compatible quotient topology or the quotient σ-algebra. -/
private theorem metric_traits (X : Type*) [MetricSpace X] [CompactSpace X] :
    T2Space X ∧ TopologicalSpace.PseudoMetrizableSpace X ∧ SecondCountableTopology X :=
  ⟨inferInstance,inferInstance,EMetric.secondCountable_of_sigmaCompact X⟩

local instance lens_t2 (k : ℕ) [NeZero k] : T2Space (Lens k) :=
  (@metric_traits (Lens k) (lensMetric k) Quotient.compactSpace).1
local instance lens_met (k : ℕ) [NeZero k] : TopologicalSpace.PseudoMetrizableSpace (Lens k) :=
  (@metric_traits (Lens k) (lensMetric k) Quotient.compactSpace).2.1
local instance lens_countable (k : ℕ) [NeZero k] : SecondCountableTopology (Lens k) :=
  (@metric_traits (Lens k) (lensMetric k) Quotient.compactSpace).2.2
local instance lens_borel (k : ℕ) [NeZero k] : BorelSpace (Lens k) := Quotient.borelSpace

instance lens_finite (k : ℕ) [NeZero k] : IsFiniteMeasure (lensMeasure k) := by
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩;intro ht
  have h := unitLensVolume_eq k (NeZero.pos k)
  simp only [unitLensVolume,measureReal_def,ht,ENNReal.toReal_top] at h
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hp : 0 < Real.pi^4/(3*(k:ℝ)) := by positivity
  exact hp.ne' h.symm

/-- Lᵖ representatives of finite combinations of the verified geometric
quotient harmonics. No modes beyond the original counted ones are adjoined. -/
def lpTower (k : ℕ) [NeZero k] (p : ℝ≥0∞) [Fact (1≤p)] : Submodule ℂ (Lp ℂ p (lensMeasure k)) :=
  (tower k).map (ContinuousMap.toLp p (lensMeasure k) ℂ).toLinearMap

theorem tower_Lp_dense (k : ℕ) [NeZero k] (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞) :
    Dense (lpTower k p : Set (Lp ℂ p (lensMeasure k))) := by
  let T : C(Lens k,ℂ) →L[ℂ] Lp ℂ p (lensMeasure k) := ContinuousMap.toLp p (lensMeasure k) ℂ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℂ (lensMeasure k) ℂ hp
  exact hd.dense_image T.continuous (tower_uniformly_dense k)

theorem tower_L2_complete (k : ℕ) [NeZero k] : (lpTower k 2).topologicalClosure=⊤ :=
  SetLike.ext' (tower_Lp_dense k 2 (by norm_num)).closure_eq

end AdS4CFT3.LensHilbert
#print axioms AdS4CFT3.LensHilbert.tower_L2_complete
