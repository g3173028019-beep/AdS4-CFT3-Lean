import AdS4CFT3.D4FluxAnyRankFlavorCharacter
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite diagonal interpolation for the full microscopic magnetic block

A finite set of actual field configurations suffices to read any
chosen occupation coordinate of the residual compact-gauge
covariant, uniformly in the polynomial. All sample points have
first matter matrix equal to the identity and second matrix
diagonal. This allows independent color blocks to be separated
without assuming a product state or passing to rational functions.
The construction returns finite linear combinations of evaluations;
no claim of canonical choice or optimal numerical conditioning. -/
noncomputable section
namespace AdS4CFT3.D4FluxMagneticBlockInterpolation
open Module MvPolynomial Matrix
open D4FluxTwoFlavorColorLaw (P Ind inputs val)
open D4FluxAnyRankWeylCoefficientSpace (space amp States transform)
open D4FluxAnyRankFlavorCharacter (coordEquiv)
abbrev Point (n:ℕ):=Fin n→ℂ
def sampleField {n:ℕ} (y:Point n):Ind n→ℂ:=inputs 1 (Matrix.diagonal y)
def probe (n p:ℕ) (y:Point n):Dual ℂ (space n p) where
  toFun F:=val F.val 1 (diagonal y)
  map_add' _ _:=by simp [val]
  map_smul' a F:=by simp [val,MvPolynomial.smul_eq_C_mul]
theorem complete (n p:ℕ):Submodule.span ℂ (Set.range (probe n p))=⊤ := by
  let W:=Submodule.span ℂ (Set.range (probe n p))
  have vanished:W.dualCoannihilator=⊥:=by
    apply le_antisymm _ bot_le
    intro F HF;change F=0
    apply Subtype.ext;apply D4FluxAnyRankDiagonalRestriction.determines F.property (space n p).zero_mem
    intro y
    have eq:probe n p y F=0:=(Submodule.mem_dualCoannihilator F).mp HF _ (Submodule.subset_span ⟨y,rfl⟩)
    simpa [probe,val] using eq
  change W=⊤
  rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),vanished,Submodule.dualAnnihilator_bot]
def amplitude (n p:ℕ) (s:States n p):Dual ℂ (space n p):=(LinearMap.proj s).comp (transform n p)
theorem finite_readout (n p:ℕ) (s:States n p):
    ∃c:Point n→₀ℂ, (c.sum fun y a=>a•probe n p y)=amplitude n p s := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  simp [complete]
def weights (n p:ℕ) (s:States n p):Point n→₀ℂ:=(finite_readout n p s).choose
theorem readout {n p:ℕ} (F:space n p) (s:States n p):
    ∑y∈(weights n p s).support,weights n p s y*(eval (sampleField y) F.val)=amp F s := by
  have E:=LinearMap.congr_fun (finite_readout n p s).choose_spec F
  simpa [weights,Finsupp.sum,probe,sampleField,amplitude,transform,val] using E
theorem detects {n p:ℕ} (F G:space n p)
    (h:∀(s:States n p) y,y∈(weights n p s).support→eval (sampleField y) F.val=eval (sampleField y) G.val):
    F=G := by
  apply D4FluxAnyRankWeylCoefficientSpace.injective n p;funext s
  change amp F s=amp G s;rw [←readout,←readout]
  exact Finset.sum_congr rfl (fun y hy=>congrArg (_*·) (h s y hy))
end AdS4CFT3.D4FluxMagneticBlockInterpolation
#print axioms AdS4CFT3.D4FluxMagneticBlockInterpolation.readout
