import AdS4CFT3.LensOrthogonality
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Hilbert basis of L²(S⁷/μₖ) with degree labels and the exact already
calculated multiplicities. The choice of orthonormal basis inside each
degenerate finite block is noncanonical. Every basis vector is represented
by one of the actual smooth polynomial modes. -/
noncomputable section
namespace AdS4CFT3.LensAngularBasis
open MeasureTheory Gravity ABJM LensFischer LensHilbert LensOrthogonality
open scoped ENNReal
attribute [local instance] LensHilbert.lens_borel

instance lens_open_pos (k : ℕ) [NeZero k] : (lensMeasure k).IsOpenPosMeasure := by
  let _ : sphereAngular.IsOpenPosMeasure := inferInstanceAs ((volume : Measure Transverse).toSphere.IsOpenPosMeasure)
  have h : Function.Surjective (LensCover.projection k) := by
    intro z;induction z using Quotient.inductionOn with | _ s => exact ⟨s,rfl⟩
  have c : Continuous (LensCover.projection k) := continuous_quotient_mk'
  have : (Measure.map (LensCover.projection k) sphereAngular).IsOpenPosMeasure := c.isOpenPosMeasure_map h
  change ((k:ℝ≥0∞)⁻¹ • Measure.map (LensCover.projection k) sphereAngular).IsOpenPosMeasure
  exact Measure.isOpenPosMeasure_smul (Measure.map (LensCover.projection k) sphereAngular) (ENNReal.inv_ne_zero.mpr (by simp))

abbrev H (k : ℕ) := Lp ℂ 2 (lensMeasure k)

def contModes (k d : ℕ) : totalModes k d →ₗ[ℂ] C(Lens k,ℂ) where
  toFun := mode k d
  map_add' p q := ContinuousMap.ext (fun x => congrFun ((totalLensRestriction k d).map_add p q) x)
  map_smul' c p := ContinuousMap.ext (fun x => congrFun ((totalLensRestriction k d).map_smul c p) x)

def modeVector (k d : ℕ) [NeZero k] : totalModes k d →ₗ[ℂ] H k :=
  (ContinuousMap.toLp 2 (lensMeasure k) ℂ).toLinearMap.comp (contModes k d)

theorem modeVector_injective (k d : ℕ) [NeZero k] : Function.Injective (modeVector k d) := by
  intro p q he
  have h : mode k d p = mode k d q := ContinuousMap.toLp_injective (lensMeasure k) he
  exact totalLensRestriction_injective k d (congrArg DFunLike.coe h)

def level (k d : ℕ) [NeZero k] : Submodule ℂ (H k) := LinearMap.range (modeVector k d)

instance level_finite (k d : ℕ) [NeZero k] : Module.Finite ℂ (level k d) := by
  have : Module.Finite ℂ (totalModes k d) := Module.Finite.of_surjective
    (totalModeBidegreeEquiv k d).symm.toLinearMap (totalModeBidegreeEquiv k d).symm.surjective
  exact Module.Finite.of_surjective (modeVector k d).rangeRestrict (by rintro ⟨_,p,hp⟩;exact ⟨p,Subtype.ext hp⟩)

def multiplicity (k d : ℕ) := ∑ i : Fin (d+1),
  if (k:ℤ) ∣ ((i.val:ℤ) - ((d-i.val : ℕ):ℤ)) then
    (i.val+3).choose 3 * (d-i.val+3).choose 3 - (i.val+2).choose 3 * (d-i.val+2).choose 3 else 0

theorem level_dim (k d : ℕ) [NeZero k] : Module.finrank ℂ (level k d) = multiplicity k d :=
  (LinearMap.finrank_range_of_inj (modeVector_injective k d)).trans (total_orbifold_polynomial_count k d)

def blockBasis (k d : ℕ) [NeZero k] : OrthonormalBasis (Fin (multiplicity k d)) ℂ (level k d) :=
  (stdOrthonormalBasis ℂ (level k d)).reindex (finCongr (level_dim k d))

abbrev Index (k : ℕ) := (d : ℕ) × Fin (multiplicity k d)

def normalized (k : ℕ) [NeZero k] (i : Index k) : H k := (blockBasis k i.1 i.2).val

theorem level_orthogonal (k a b : ℕ) [NeZero k] (hab : a≠b) {v w : H k}
    (hv : v ∈ level k a) (hw : w ∈ level k b) : inner ℂ v w=0 := by
  obtain ⟨p,rfl⟩ := hv;obtain ⟨q,rfl⟩ := hw
  exact different_degrees_orthogonal k a b hab p q

theorem normalized_orthonormal (k : ℕ) [NeZero k] : Orthonormal ℂ (normalized k) := by
  refine ⟨fun i => (blockBasis k i.1).orthonormal.1 i.2,?_⟩
  rintro ⟨d,i⟩ ⟨e,j⟩ hij
  by_cases h : d=e
  · subst e;apply (blockBasis k d).orthonormal.2
    intro he;change i=j at he; subst j;exact hij rfl
  · exact level_orthogonal k d e h (blockBasis k d i).property (blockBasis k e j).property

theorem block_in_span (k d : ℕ) [NeZero k] : level k d ≤ Submodule.span ℂ (Set.range (normalized k)) := by
  let W := Submodule.span ℂ (Set.range (normalized k))
  have h : (⊤ : Submodule ℂ (level k d)) ≤ W.comap (level k d).subtype := by
    rw [←(blockBasis k d).toBasis.span_eq,Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨⟨d,a⟩,rfl⟩
  intro v hv;exact h (show (⟨v,hv⟩ : level k d) ∈ (⊤ : Submodule ℂ (level k d)) from trivial)

theorem span_dense (k : ℕ) [NeZero k] : ⊤ ≤ (Submodule.span ℂ (Set.range (normalized k))).topologicalClosure := by
  rw [←tower_L2_complete k]
  apply Submodule.topologicalClosure_mono
  unfold lpTower tower;rw [Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨d,p,rfl⟩,rfl⟩
  exact block_in_span k d ⟨p,rfl⟩

def harmonicBasis (k : ℕ) [NeZero k] : HilbertBasis (Index k) ℂ (H k) :=
  HilbertBasis.mk (normalized_orthonormal k) (span_dense k)

theorem basis_is_mode (k : ℕ) [NeZero k] (i : Index k) :
    ∃ p : totalModes k i.1, modeVector k i.1 p=harmonicBasis k i := by
  have he : ⇑(harmonicBasis k) = normalized k := HilbertBasis.coe_mk _ _
  rw [he];exact (blockBasis k i.1 i.2).property

theorem expansion (k : ℕ) [NeZero k] (u : H k) :
    HasSum (fun i => inner ℂ (harmonicBasis k i) u • harmonicBasis k i) u := by
  simpa only [←(harmonicBasis k).repr_apply_apply] using (harmonicBasis k).hasSum_repr u

end AdS4CFT3.LensAngularBasis
#print axioms AdS4CFT3.LensAngularBasis.expansion
