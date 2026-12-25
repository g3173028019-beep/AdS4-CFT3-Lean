import AdS4CFT3.D4FluxGNOStackBifundamental
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Data.Matrix.Basis

/-! # Neutral block's compact Ward identity for a scalar/antiscalar meson

The mixed bilinear is initially arbitrary on all entries of its two
rectangular fields. Invariance under both full compact gauge nodes
implies left and right balancing over the *entire* matrix algebra:
each complex color matrix is a linear combination of unitaries.
Thus a general bilinear reduces to one tracial functional of AB.
No Feynman/large-N trace ansatz or restriction to commuting matrices
is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralBlockBilinearWard
open Matrix Module
open scoped Matrix.Norms.L2Operator
open ABJM (ColorMatrix UN bifundamental)
abbrev Bilinear (n:ℕ):=ColorMatrix n→ₗ[ℂ]ColorMatrix n→ₗ[ℂ]ℂ
def invariant {n:ℕ} (F:Bilinear n):Prop:=∀(U V:UN n) (A B:ColorMatrix n),F (bifundamental (U,V) A) (bifundamental (V,U) B)=F A B
theorem compact_left {n:ℕ} {F:Bilinear n} (h:invariant F) (U:UN n) (A B:ColorMatrix n):F (U.val*A) B=F A (B*U.val) := by
  have e:=h U 1 A (B*U.val)
  simpa [bifundamental,Matrix.mul_assoc,Unitary.coe_mul_star_self] using e
theorem compact_right {n:ℕ} {F:Bilinear n} (h:invariant F) (U:UN n) (A B:ColorMatrix n):F (A*U.val) B=F A (U.val*B) := by
  have e:=h 1 U (A*U.val) B
  simpa [bifundamental,Matrix.mul_assoc,Unitary.coe_mul_star_self] using e.symm
theorem matrix_left {n:ℕ} {F:Bilinear n} (h:invariant F) (T A B:ColorMatrix n):F (T*A) B=F A (B*T) := by
  obtain ⟨U,c,E,_⟩:=CStarAlgebra.exists_sum_four_unitary T
  rw [E,Finset.sum_mul,Finset.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl;intro i _;rw [compact_left h (U i)]
theorem matrix_right {n:ℕ} {F:Bilinear n} (h:invariant F) (T A B:ColorMatrix n):F (A*T) B=F A (T*B) := by
  obtain ⟨U,c,E,_⟩:=CStarAlgebra.exists_sum_four_unitary T
  rw [E,Finset.mul_sum,Finset.sum_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl;intro i _;rw [compact_right h (U i)]
theorem contracted {n:ℕ} {F:Bilinear n} (h:invariant F) (A B:ColorMatrix n):F A B=F 1 (A*B) := by simpa using matrix_right h A 1 B
theorem cyclic {n:ℕ} {F:Bilinear n} (h:invariant F) (A B:ColorMatrix n):F 1 (A*B)=F 1 (B*A) := by
  rw [←contracted h];simpa using matrix_left h A 1 B
end AdS4CFT3.D4FluxNeutralBlockBilinearWard
#print axioms AdS4CFT3.D4FluxNeutralBlockBilinearWard.cyclic
