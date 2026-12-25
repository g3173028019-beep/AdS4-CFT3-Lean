import AdS4CFT3.FreundRubin
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.Topology.Instances.Matrix

/-! # Actual exterior derivatives and wedge square of separated flux forms
The product-chart projection pullbacks are continuous alternating maps, not
postulated to be closed. The Chern–Simons square is the actual signed shuffle
product of the same electric four-form, rearranged to Fin 8 and contracted
from ℝ ⊗ ℝ back to ℝ by scalar multiplication.
-/
noncomputable section
namespace AdS4CFT3.FluxForms
open scoped TensorProduct
abbrev Coord (d : ℕ) := Fin d → ℝ
abbrev X := Coord 4 × Coord 7
abbrev Form (d p : ℕ) := Coord d [⋀^Fin p]→L[ℝ] ℝ
abbrev BulkForm (p : ℕ) := X [⋀^Fin p]→L[ℝ] ℝ

/-- The ordinary ordered determinant, promoted to a continuous alternating top form. -/
def coordinateVolume (n : ℕ) : Form n n :=
  { Matrix.detRowAlternating with
    cont := by exact (continuous_id : Continuous (id : Matrix (Fin n) (Fin n) ℝ → _)).matrix_det }

/-- Above top degree an alternating map vanishes because each tested
tuple of arguments is linearly dependent. -/
theorem zero_of_above_top {n : ℕ} {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (f : Coord n [⋀^ι]→ₗ[ℝ] V) (h : n < Fintype.card ι) :
    f = 0 := by
  apply AlternatingMap.ext; intro v
  apply f.map_linearDependent; intro hv
  have hb := hv.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  exact (not_lt_of_ge hb) h

theorem top_closed {n : ℕ} (ω : Coord n → Form n n) (x : Coord n) : extDeriv ω x = 0 :=
  ContinuousAlternatingMap.toAlternatingMap_injective
    (zero_of_above_top (extDeriv ω x).toAlternatingMap (by simp))

def fstCL : X →L[ℝ] Coord 4 := ContinuousLinearMap.fst ℝ _ _
def sndCL : X →L[ℝ] Coord 7 := ContinuousLinearMap.snd ℝ _ _

def leftPull {n} (ω : Coord 4 → Form 4 n) (x : X) : BulkForm n :=
  (ω x.1).compContinuousLinearMap fstCL

def rightPull {n} (ω : Coord 7 → Form 7 n) (x : X) : BulkForm n :=
  (ω x.2).compContinuousLinearMap sndCL

theorem left_closed (ω : Coord 4 → Form 4 4) (x : X) (hω : DifferentiableAt ℝ ω x.1) :
    extDeriv (leftPull ω) x = 0 := by
  have h := extDeriv_pullback (f := (fstCL : X → Coord 4)) (x := x) (r := 2)
    hω fstCL.contDiff.contDiffAt (by simp)
  simp only [ContinuousLinearMap.fderiv,top_closed] at h
  exact h.trans (by ext v; rfl)

theorem right_closed (ω : Coord 7 → Form 7 7) (x : X) (hω : DifferentiableAt ℝ ω x.2) :
    extDeriv (rightPull ω) x = 0 := by
  have h := extDeriv_pullback (f := (sndCL : X → Coord 7)) (x := x) (r := 2)
    hω sndCL.contDiff.contDiffAt (by simp)
  simp only [ContinuousLinearMap.fderiv,top_closed] at h
  exact h.trans (by ext v; rfl)

set_option maxRecDepth 2500 in
/-- Shuffle/multilinearity proof, not an assumption that wedge commutes with pullback. -/
theorem wedge_natural {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : Coord 4 [⋀^ι]→ₗ[ℝ] ℝ) (b : Coord 4 [⋀^κ]→ₗ[ℝ] ℝ) (P : X →ₗ[ℝ] Coord 4) :
    (a.compLinearMap P).domCoprod (b.compLinearMap P) = (a.domCoprod b).compLinearMap P := by
  apply AlternatingMap.ext; intro v
  simp only [AlternatingMap.compLinearMap_apply,AlternatingMap.domCoprod_apply,sum_apply]
  apply Finset.sum_congr rfl; intro σ _
  induction σ using Quotient.inductionOn with
  | _ σ =>
    rw [AlternatingMap.domCoprod.summand_mk'',AlternatingMap.domCoprod.summand_mk'']
    rfl

def wedge44 (a b : BulkForm 4) : X [⋀^Fin 8]→ₗ[ℝ] ℝ :=
  ((TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap
    (a.toAlternatingMap.domCoprod b.toAlternatingMap)).domDomCongr finSumFinEquiv

theorem electric_wedge_square (ω : Coord 4 → Form 4 4) (x : X) :
    wedge44 (leftPull ω x) (leftPull ω x) = 0 := by
  let a := (ω x.1).toAlternatingMap
  have h : (a.compLinearMap fstCL.toLinearMap).domCoprod (a.compLinearMap fstCL.toLinearMap) = 0 := by
    rw [wedge_natural]
    have hz := zero_of_above_top (a.domCoprod a) (by simp)
    rw [hz]; rfl
  change ((TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap
    ((a.compLinearMap fstCL.toLinearMap).domCoprod (a.compLinearMap fstCL.toLinearMap))).domDomCongr _ = _
  rw [h]
  apply AlternatingMap.ext; intro v; simp

def externalScale (L : ℝ) (x : Coord 4) : ℝ := L/x 0
def internalScale (R : ℝ) (y : Coord 7) : ℝ := 2*R/(1+∑ j, y j^2)

def fourVolume (L f : ℝ) (x : Coord 4) : Form 4 4 := (f*externalScale L x^4) • coordinateVolume 4
def sevenVolume (R f : ℝ) (y : Coord 7) : Form 7 7 := (f*internalScale R y^7) • coordinateVolume 7

def electric (L f : ℝ) : X → BulkForm 4 := leftPull (fourVolume L f)
def magnetic (R f : ℝ) : X → BulkForm 7 := rightPull (sevenVolume R f)

theorem fourVolume_diff (L f : ℝ) (x : Coord 4) (hz : x 0 ≠ 0) : DifferentiableAt ℝ (fourVolume L f) x := by
  unfold fourVolume externalScale
  fun_prop (disch := assumption)

theorem internal_den_pos (y : Coord 7) : 0 < 1+∑ j, y j^2 := by
  positivity

theorem sevenVolume_diff (R f : ℝ) (y : Coord 7) : DifferentiableAt ℝ (sevenVolume R f) y := by
  unfold sevenVolume internalScale
  fun_prop (disch := exact (internal_den_pos y).ne')

theorem bianchi (L f : ℝ) (x : X) (hz : x.1 0 ≠ 0) : extDeriv (electric L f) x = 0 :=
  left_closed _ x (fourVolume_diff L f _ hz)

theorem magnetic_closed (R f : ℝ) (x : X) : extDeriv (magnetic R f) x = 0 :=
  right_closed _ x (sevenVolume_diff R f _)

theorem maxwell_cs (L R f : ℝ) (x : X) :
    (extDeriv (magnetic R (-f)) x).toAlternatingMap +
      (1/2 : ℝ) • wedge44 (electric L f x) (electric L f x) = 0 := by
  rw [magnetic_closed,electric,electric_wedge_square]
  simp

end AdS4CFT3.FluxForms
