import AdS4CFT3.D4FluxActualCartanSpinScalarComponents
import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry

/-! # Exact actual four-weight harmonic Weyl multiplicity

The true fixed-chirality harmonic spinor is exactly eight
scalar harmonic components. Independent geometric Spin
characters shift each component's scalar orbital weight by
the actual Fock bit vector. For all odd doubled weights,
this gives a genuine product equivalence with the eight
explicitly counted scalar Cartan sectors. Non-odd weights
give the zero space. The resulting harmonic multiplicity
is an exact finite sum of scalar ranks, with no assumed
spinor branching formula.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanHarmonicSpinRank
open D4FluxActualCartanSpinScalarComponents (allOdd shiftedOrbit shifted_components actual_even_harmonic_zero)
open D4FluxActualCartanOrdinaryFischerSpaces (harmonicCartan cartanField coefficient_mem)
open D4FluxActualCartanScalarHarmonicGeometry (scalarCartesianCartan true_scalar_character actual_scalar_cartan_rank)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualNullScalarCartanProjection (ScalarWeightSupport)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component fromComponents fromComponents_mem)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualNullCoframeTransform (polynomialInverse)
open D4FluxActualSpinPlanePolynomialCharge (TorusCharged)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

abbrev Component (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (s:Ket):Submodule ℂ P:=
  scalarCartesianCartan n (shiftedOrbit q b s)

theorem component_cartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (Q:allOdd q)
    (f:harmonicCartan b n q) (s:Ket):f.val b s∈Component b n q s:=by
  have E:=(HS_mem b n f.val).mp f.2.1
  refine ⟨scalar_component n f.val E.1 b s,?_⟩
  apply (true_scalar_character _ _).mpr
  have W:TorusCharged q (toNull f.val):=(coefficient_mem _ _).mp f.2.2
  exact (shifted_components q Q _).mp W b s

theorem assembled_component_cartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (Q:allOdd q)
    (u:∀s:Ket,Component b n q s):
    fromComponents b n (fun s=>⟨(u s).val,(u s).2.1⟩)∈harmonicCartan b n q:=by
  refine ⟨fromComponents_mem b n (fun s=>⟨(u s).val,(u s).2.1⟩),?_⟩
  apply (coefficient_mem _ _).mpr
  apply (shifted_components q Q _).mpr
  intro c s
  change ScalarWeightSupport (shiftedOrbit q c s)
    (polynomialInverse (fromComponents b n (fun t=>⟨(u t).val,(u t).2.1⟩) c s))
  by_cases E:c=b
  · subst c
    simpa only [fromComponents,if_true] using (true_scalar_character _ _).mp (u s).2.2
  · simp only [fromComponents,if_neg E,map_zero]
    intro e H
    simp at H

def harmonicCartanComponentEquiv (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (Q:allOdd q):
    harmonicCartan b n q≃ₗ[ℂ](∀s:Ket,Component b n q s) where
  toFun f s:=⟨f.val b s,component_cartan b n q Q f s⟩
  invFun u:=⟨fromComponents b n (fun s=>⟨(u s).val,(u s).2.1⟩),assembled_component_cartan b n q Q u⟩
  left_inv f:=by
    apply Subtype.ext
    funext c s
    have E:=(HS_mem b n f.val).mp f.2.1
    by_cases C:c=b
    · subst c;simp [fromComponents]
    · simp [fromComponents,C,E.2 c C s]
  right_inv u:=by
    funext s
    apply Subtype.ext
    simp [fromComponents]
  map_add' f g:=by funext s;exact Subtype.ext rfl
  map_smul' a f:=by funext s;exact Subtype.ext rfl

def scalarMultiplicity (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0
def harmonicMultiplicity (b:Bool) (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  if allOdd q then ∑s:Ket,scalarMultiplicity n (shiftedOrbit q b s) else 0

theorem true_harmonic_spin_cartan_rank (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (harmonicCartan b n q)=harmonicMultiplicity b n q:=by
  by_cases Q:allOdd q
  · rw [harmonicMultiplicity,if_pos Q,(harmonicCartanComponentEquiv b n q Q).finrank_eq,Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro s _
    exact actual_scalar_cartan_rank n (shiftedOrbit q b s)
  · rw [harmonicMultiplicity,if_neg Q,actual_even_harmonic_zero b n q Q,finrank_bot]

end D4FluxActualCartanHarmonicSpinRank
#print axioms AdS4CFT3.D4FluxActualCartanHarmonicSpinRank.true_harmonic_spin_cartan_rank
