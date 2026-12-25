import AdS4CFT3.LensDifferentialCore
import AdS4CFT3.HilbertResolvent

/-! The geometric scalar lens Laplacian has compact resolvent. The entire
unbounded spectrum, not only its point part, consists exactly of
d(d+6) with the orbifold-allowed polynomial multiplicities. -/
noncomputable section
namespace AdS4CFT3.LensResolvent
open Gravity ABJM LensAngularBasis LensSpectralOperator HilbertResolvent LensDifferentialCore
open scoped ENNReal Topology LinearPMap
variable (k : ℕ) [NeZero k]

def degreeCutoff (N : ℕ) : Finset (Index k) :=
  (Finset.range N).sigma (fun d => (Finset.univ : Finset (Fin (LensAngularBasis.multiplicity k d))))

theorem mem_degreeCutoff (N : ℕ) (i : Index k) : i∈degreeCutoff k N ↔ i.1<N := by
  simp [degreeCutoff]

theorem escapes : Escapes (eigenvalue k) := by
  intro a;obtain ⟨N,hN⟩ := exists_nat_gt a;refine ⟨degreeCutoff k N,?_⟩;intro i hi
  have h : N ≤ i.1 := le_of_not_gt (mt (mem_degreeCutoff k N i).mpr hi)
  have hd : (N:ℝ) ≤ i.1 := by exact_mod_cast h
  have hpos : 0≤(i.1:ℝ) := Nat.cast_nonneg _
  change a≤(i.1:ℝ)*(i.1+6)
  nlinarith [sq_nonneg (i.1:ℝ)]

def Allowed (z : ℂ) : Prop :=
  ∃ d : ℕ, 0<LensAngularBasis.multiplicity k d ∧ z=(angularEigenvalue d:ℂ)

theorem not_allowed (z : ℂ) : ¬Allowed k z ↔ ∀ i : Index k, (eigenvalue k i:ℂ)≠z := by
  constructor
  · intro h i he;exact h ⟨i.1,Nat.zero_lt_of_lt i.2.isLt,he.symm⟩
  · rintro h ⟨d,hd,he⟩;exact h ⟨d,⟨0,hd⟩⟩ he.symm

/-- Full spectral equality for the self-adjoint closure of the actual
stereographic differential operator on polynomials. -/
theorem spectrum_exact (z : ℂ) :
    ¬ Regular (differentialCore k).closure z ↔ Allowed k z := by
  rw [closure_eq,positiveLaplacian,regular_iff _ _ _ (escapes k)]
  exact (not_congr (not_allowed k z).symm).trans not_not

theorem compact_inverse (z : ℂ) (hz : ¬Allowed k z) :
    ∃ R : H k →L[ℂ] H k, Resolves (differentialCore k).closure z R ∧ IsCompactOperator R := by
  rw [closure_eq,positiveLaplacian]
  exact compact_resolvent _ _ _ (escapes k) ((not_allowed k z).mp hz)

/-- The ordinary positive compact resolvent at -1 exists at every k≥1. -/
theorem compact_at_neg_one :
    ∃ R : H k →L[ℂ] H k, Resolves (differentialCore k).closure (-1) R ∧ IsCompactOperator R := by
  apply compact_inverse;rintro ⟨d,_,hd⟩
  have he := congrArg Complex.re hd
  have hn : 0≤angularEigenvalue d := by dsimp [angularEigenvalue];positivity
  simp at he;linarith

end AdS4CFT3.LensResolvent
#print axioms AdS4CFT3.LensResolvent.spectrum_exact
#print axioms AdS4CFT3.LensResolvent.compact_inverse
