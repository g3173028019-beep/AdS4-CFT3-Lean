import AdS4CFT3.D4VacuumMatterVariation
import AdS4CFT3.D4VacuumPairKernel

/-! # The exact two-color blocks inside the full finite-N potential

Extract the off-diagonal matrices of the *full* linearized three-
bracket at an arbitrary commuting ABJM vacuum. Each unordered color
pair carries two complex four-vectors u and w=conj δYⱼᵢ; different
pairs do not couple in the quadratic potential. Diagonal variations
are unrestricted. This is a statement about non-diagonal fluctuations
of the interacting quartic/cubic tensors of the sextic action, not
a matrix-model assumption or the earlier gauge-vector pencil. -/
noncomputable section
namespace AdS4CFT3.D4VacuumColorBlocks
open Matrix
open D4VacuumMatterVariation (F Field Tensor raw tangent project component trace size quadratic)
open D4VacuumPairKernel (Pair both top wedge)
abbrev Vec:=D4CollectiveCSDiagonalVacua.V

def diagonalField {n : ℕ} (v : Fin n→Vec) : Field n :=fun a=>diagonal fun i=>v i a
def block {n : ℕ} (Z : Field n) (i j : Fin n) : Pair :=
  (fun a=>Z a i j,fun a=>star (Z a j i))

theorem upper {n : ℕ} (v : Fin n→Vec) (Z : Field n) (i j : Fin n) (b c d : F) :
    tangent (diagonalField v) Z b c d i j=top (v i) (v j) (block Z i j) b c d := by
  simp only [tangent,ABJM.threeBracket,diagonalField,Matrix.sub_apply,Matrix.add_apply,
    Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply,
    top,wedge,block]
  ring

theorem lower {n : ℕ} (v : Fin n→Vec) (Z : Field n) (i j : Fin n) (b c d : F) :
    star (tangent (diagonalField v) Z b c d j i)=(both (v i) (v j) (block Z i j)).2 b c d := by
  rw [upper]
  simp only [both,top,wedge,block,Prod.swap,Pi.star_apply,star_add,star_mul,star_sub,star_star]
  ring

theorem no_diagonal_force {n : ℕ} (v : Fin n→Vec) (Z : Field n) (i : Fin n) (b c d : F) :
    tangent (diagonalField v) Z b c d i i=0 := by
  rw [upper];simp only [top,wedge,block];ring

theorem projected_entry {n : ℕ} (v : Fin n→Vec) (Z : Field n) (i j : Fin n) (b c d : F) :
    project n (tangent (diagonalField v) Z) b c d i j =
      2*top (v i) (v j) (block Z i j) b c d-
      (if b=c then ∑ e,top (v i) (v j) (block Z i j) e e d else 0)+
      (if b=d then ∑ e,top (v i) (v j) (block Z i j) e e c else 0) := by
  change component _ b c d i j=_
  unfold component D4VacuumMatterVariation.trace
  split_ifs <;> simp only [two_nsmul,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,
    Matrix.sum_apply,upper] <;> ring

theorem block_null_iff {n : ℕ} (v : Fin n→Vec) (Z : Field n) :
    quadratic (diagonalField v) Z=0 ↔ ∀ i j,i≠j → both (v i) (v j) (block Z i j)=0 := by
  rw [D4VacuumMatterVariation.quadratic_zero]
  constructor
  · intro h i j _
    apply Prod.ext <;> funext b c d
    · change top (v i) (v j) (block Z i j) b c d=0
      rw [← upper,h];rfl
    · change (both (v i) (v j) (block Z i j)).2 b c d=0
      rw [← lower,h];simp
  · intro h;funext b c d;ext i j
    change tangent (diagonalField v) Z b c d i j=0
    by_cases e:i=j
    · subst j;apply no_diagonal_force
    · rw [upper];exact congrFun (congrFun (congrFun (congrArg Prod.fst (h i j e)) b) c) d

/-- Every off-diagonal fluctuation in the nullspace at a pair of
projectively independent eigenvalues has a unique upper/lower
unitary-gauge origin. The other color pairs are not fixed here. -/
theorem recover_gauge {n : ℕ} {v : Fin n→Vec} {Z : Field n}
    (null : quadratic (diagonalField v) Z=0) {i j : Fin n} (ij : i≠j)
    {p q : F} (pivot : wedge (v i) (v j) p q≠0) :
    block Z i j=D4VacuumPairKernel.gauge (v i) (v j)
      (D4VacuumPairKernel.pivotAlpha (v i) (v j) (block Z i j).1 p q)
      (D4VacuumPairKernel.pivotBeta (v i) (v j) (block Z i j).1 p q) := by
  apply D4VacuumPairKernel.reconstruction pivot
  exact congrArg Prod.fst ((block_null_iff v Z).mp null i j ij)

end AdS4CFT3.D4VacuumColorBlocks
#print axioms AdS4CFT3.D4VacuumColorBlocks.block_null_iff
#print axioms AdS4CFT3.D4VacuumColorBlocks.recover_gauge
