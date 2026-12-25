import AdS4CFT3.LensFlatSections
import AdS4CFT3.LensSpinorL2
/-! The completed L² spinor space used by the lens Dirac operator is
exactly the completion (in the same sphere volume normalization) of
actual continuous sections of the associated angular spin-component
lines. The flat twisting adds t to each of the positive chirality
ambient spin weights, not a common arbitrary phase after projection. -/
noncomputable section
namespace AdS4CFT3.LensSpinSections
open Gravity ABJM HopfClifford LensFlatSections HopfWeightedDensity LensSpinorL2
open SpinorEigenDensity MonogenicRestriction LensSpinorSections SpinorWeightCoordinates
abbrev Fields (k:ℕ) [NeZero k] (t:ℤ):=∀w:SpinState,sections k (wt t w)
def coords (k:ℕ) [NeZero k] (t:ℤ):Fields k t→ₗ[ℂ]V where
  toFun f w:=(sectionEquiv k (wt t w) (f w)).val
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def image (k:ℕ) [NeZero k] (t:ℤ):Submodule ℂ Hilb:=
  (lift.toLinearMap.comp (coords k t)).range
theorem section_modes (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool) (F:Modes k t d b):
    ∃s:Fields k t,coords k t s=eigen k t d b F:=by
  let f:V:=eigen k t d b F
  have h (w:SpinState):f w∈sector k (wt t w):=
    scalar_cov ((deck_iff k t _).mp (rep_deck (b:=b) F.val.property.2) w.val)
  refine ⟨fun w=>(sectionEquiv k (wt t w)).symm ⟨f w,h w⟩,?_⟩
  funext w;exact congrArg Subtype.val ((sectionEquiv k (wt t w)).apply_symm_apply ⟨f w,h w⟩)
theorem core_in (k:ℕ) [NeZero k] (t:ℤ):L2core k t ≤ image k t:=by
  apply Submodule.map_le_iff_le_comap.mpr;apply Submodule.span_le.mpr
  rintro _ ⟨d,b,F,rfl⟩
  obtain ⟨s,h⟩:=section_modes k t d b F
  exact ⟨s,congrArg lift h⟩
theorem completion (k:ℕ) [NeZero k] (t:ℤ):(image k t).topologicalClosure=equivariant k t:=by
  apply le_antisymm
  · apply (image k t).topologicalClosure_minimal _ (closed_equiv _ _)
    rintro v ⟨f,rfl⟩
    rw [←complete]
    have dense:=uniform k t (coords k t f) (fun w=>(sectionEquiv k (wt t w) (f w)).property)
    exact mem_closure_image lift.continuous.continuousAt dense
  · rw [←complete];exact Submodule.topologicalClosure_mono (core_in k t)

end AdS4CFT3.LensSpinSections
#print axioms AdS4CFT3.LensSpinSections.completion
