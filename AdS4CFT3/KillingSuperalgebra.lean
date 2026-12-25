import AdS4CFT3.GlobalKillingSpinors
import AdS4CFT3.Orthosymplectic

/-! The odd block is identified by a real linear equivalence with the
actual global bulk Killing solutions. Orthogonal internal coordinates come
from the Euclidean inner product on the Fock representatives, not an
arbitrarily declared Kronecker pairing. The Lie superbracket here is a
representation construction; equality with all spacetime Killing currents
requires additional geometric identities. -/
noncomputable section
namespace AdS4CFT3.KillingSuperalgebra
open HopfClifford HopfSpinCover HopfMajorana GravitinoClifford Orthosymplectic
open scoped RealInnerProductSpace

abbrev RealSpin (k : ℕ) (q : ℤ) := majorana (fixedChiral k q)
abbrev H := EuclideanSpace ℂ State
def toH : Spinor ≃ₗ[ℝ] H := (WithLp.linearEquiv 2 ℝ Spinor).symm
def block (k : ℕ) (q : ℤ) : Submodule ℝ H := (RealSpin k q).map toH.toLinearMap
def toBlock (k : ℕ) (q : ℤ) : RealSpin k q ≃ₗ[ℝ] block k q :=
  Submodule.equivMapOfInjective _ toH.injective _
def N (k : ℕ) (q : ℤ) := Module.finrank ℝ (block k q)
def frame (k : ℕ) (q : ℤ) : OrthonormalBasis (Fin (N k q)) ℝ (block k q) := stdOrthonormalBasis ℝ (block k q)
def coords (k : ℕ) (q : ℤ) : RealSpin k q ≃ₗ[ℝ] (Fin (N k q)→ℝ) :=
  ((toBlock k q).trans (frame k q).repr.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ _)

theorem metric_coords (k : ℕ) (q : ℤ) (u v : RealSpin k q) :
    (∑ i,coords k q u i*coords k q v i)=∑ s : State, inner ℝ (u.val s) (v.val s) := by
  let U := toBlock k q u
  let V := toBlock k q v
  let r := (frame k q).repr
  calc _ = inner ℝ (r U) (r V) := by
         rw [PiLp.inner_apply];apply Finset.sum_congr rfl;intro i _
         change r U i*r V i=r V i*r U i
         exact mul_comm _ _
       _ = inner ℝ U V := r.inner_map_map U V
       _ = ∑ s : State, inner ℝ (u.val s) (v.val s) := by
         change inner ℝ (toH u.val) (toH v.val) = _
         exact PiLp.inner_apply (𝕜:=ℝ) (toH u.val) (toH v.val)

theorem N_standard (k : ℕ) [NeZero k] : N k 0=if k≤2 then 8 else 6 :=
  (toBlock k 0).finrank_eq.symm.trans (standard_real k)
theorem N_alternate (m : ℕ) [NeZero (2*m)] : N (2*m) (m:ℤ)=if m=2 then 2 else 0 :=
  (toBlock _ _).finrank_eq.symm.trans (alternate_real m)

def oddCoordinates (L : ℝ) (k : ℕ) (q : ℤ) : GlobalKillingSpinors.solutions L k q ≃ₗ[ℝ] Odd (Fin (N k q)) :=
  (GlobalKillingSpinors.evaluation L k q).trans (LinearEquiv.piCongrRight fun _ =>
    (LensKillingSpinors.evaluation (2*L) k q).trans (coords k q))

def supercharge (L : ℝ) (k : ℕ) (q : ℤ) (ψ : GlobalKillingSpinors.solutions L k q) : Full (Fin (N k q)) :=
  embedOdd (oddCoordinates L k q ψ)

theorem supercharge_injective (L : ℝ) (k : ℕ) (q : ℤ) :
    Function.Injective (supercharge L k q) := by
  intro ψ φ h;apply (oddCoordinates L k q).injective
  exact congrArg (fun M : Full (Fin (N k q)) => Matrix.toBlocks₂₁ M) h

theorem all_odd_blocks (L : ℝ) (k : ℕ) (q : ℤ) (M : Full (Fin (N k q))) :
    homogeneous true M ↔ ∃ ψ, M=supercharge L k q ψ := by
  constructor
  · rintro ⟨Q,rfl⟩;refine ⟨(oddCoordinates L k q).symm Q,?_⟩;simp [supercharge]
  · rintro ⟨ψ,rfl⟩;exact ⟨_,rfl⟩

theorem bracket_of_fields (L : ℝ) (k : ℕ) (q : ℤ) (ψ φ : GlobalKillingSpinors.solutions L k q) :
    superBracket true true (supercharge L k q ψ) (supercharge L k q φ)=
      embedEven (ri (oddCoordinates L k q ψ) (oddCoordinates L k q φ))
        (ad (oddCoordinates L k q ψ) (oddCoordinates L k q φ)) := odd_odd _ _

end AdS4CFT3.KillingSuperalgebra
#print axioms AdS4CFT3.KillingSuperalgebra.all_odd_blocks
