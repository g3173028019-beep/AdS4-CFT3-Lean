import AdS4CFT3.M2AllRankProtectedMeasuredGradedProduct
/-!
# Complete graded algebra realization of the actual measured trace sector

Every finite degree in the measured extremal localized quotient is
the full corresponding symmetric homogeneous polynomial space.
Their ordinary symmetric polynomial algebra is a faithful total
realization: any element decomposes into a finite, unique family of
actual homogeneous measured states. The product of any two original
homogeneous states is exactly the earlier physical three-point OPE.
The finite-dimensional Hermitian forms on the measured grades are
still the actual localized forms, not the ordinary polynomial norm.
-/
noncomputable section
open scoped Classical
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace
open AdS4CFT3.M2ActualProtectedSymmetricQuotient
namespace AdS4CFT3.M2AllRankMeasuredGraded
variable {N m n:ℕ}

abbrev CompleteMeasuredAlgebra (N:ℕ):Type:=symmetricSubalgebra (Fin N) ℂ

lemma protectedValue_homogeneous (A:RealizedProtected N n):
    (protectedValue A).IsHomogeneous n:=(measuredSymmetricEquiv N n A).property.1

lemma protectedValue_symmetric (A:RealizedProtected N n):
    (protectedValue A).IsSymmetric:=(measuredSymmetricEquiv N n A).property.2

def actualGradeEmbed (N n:ℕ):RealizedProtected N n→ₗ[ℂ]CompleteMeasuredAlgebra N where
  toFun A:=⟨protectedValue A,protectedValue_symmetric A⟩
  map_add' A B:=Subtype.ext (protectedValue_add A B)
  map_smul' z A:=Subtype.ext (protectedValue_smul z A)

theorem actual_grade_embed_injective (N n:ℕ):
    Function.Injective (actualGradeEmbed N n):=by
  intro A B H
  apply protectedValue_injective
  exact congrArg (fun p:CompleteMeasuredAlgebra N=>p.val) H

theorem actual_grade_embed_product (A:RealizedProtected N m) (B:RealizedProtected N n):
    actualGradeEmbed N (m+n) (realizedProduct A B)=
      actualGradeEmbed N m A*actualGradeEmbed N n B:=
  Subtype.ext (protectedValue_mul A B)

theorem actual_grade_embed_unit:
    actualGradeEmbed N 0 (measuredVacuum N)=1:=
  Subtype.ext protectedValue_vacuum

lemma symmetric_component (p:CompleteMeasuredAlgebra N) (n:ℕ):
    (homogeneousComponent n p.val).IsSymmetric:=by
  intro π
  rw [rename_homogeneousComponent,p.property π]

/-- Recover the actual physical degree-n quotient state from the
degree-n component of a symmetric polynomial; the equality of the
two kernels has already been proved from the actual measured Gram. -/
def extractMeasuredGrade (p:CompleteMeasuredAlgebra N) (n:ℕ):RealizedProtected N n:=
  (measuredSymmetricEquiv N n).symm
    ⟨homogeneousComponent n p.val,homogeneousComponent_isHomogeneous n p.val,
      symmetric_component p n⟩

@[simp] theorem protectedValue_extracted (p:CompleteMeasuredAlgebra N) (n:ℕ):
    protectedValue (extractMeasuredGrade p n)=homogeneousComponent n p.val:=by
  simp [protectedValue,extractMeasuredGrade]

theorem extract_zero_above_degree (p:CompleteMeasuredAlgebra N) (n:ℕ)
    (H:p.val.totalDegree<n):extractMeasuredGrade p n=0:=by
  apply protectedValue_injective
  rw [protectedValue_extracted,protectedValue_zero,homogeneousComponent_eq_zero n p.val H]

theorem actual_complete_finite_sum (p:CompleteMeasuredAlgebra N):
    (∑n∈range (p.val.totalDegree+1),actualGradeEmbed N n (extractMeasuredGrade p n))=p:=by
  apply Subtype.ext
  change (↑(∑n∈range (p.val.totalDegree+1),actualGradeEmbed N n (extractMeasuredGrade p n)):DiagPoly N)=p.val
  rw [show (↑(∑n∈range (p.val.totalDegree+1),actualGradeEmbed N n (extractMeasuredGrade p n)):DiagPoly N)=
      ∑n∈range (p.val.totalDegree+1),protectedValue (extractMeasuredGrade p n) by
      exact map_sum (Subalgebra.val (symmetricSubalgebra (Fin N) ℂ)) _ _]
  simp only [protectedValue_extracted]
  exact sum_homogeneousComponent p.val

lemma grade_select (S:Finset ℕ) (f:(j:ℕ)→RealizedProtected N j) (n:ℕ):
    homogeneousComponent n (∑j∈S,protectedValue (f j))=
      if n∈S then protectedValue (f n) else 0:=by
  rw [map_sum]
  simp_rw [homogeneousComponent_of_mem (protectedValue_homogeneous _)]
  simp

theorem extract_from_finite_sum (S:Finset ℕ) (f:(j:ℕ)→RealizedProtected N j) (n:ℕ):
    extractMeasuredGrade (∑j∈S,actualGradeEmbed N j (f j)) n=
      if n∈S then f n else 0:=by
  apply protectedValue_injective
  rw [protectedValue_extracted]
  have E:(↑(∑j∈S,actualGradeEmbed N j (f j)):DiagPoly N)=∑j∈S,protectedValue (f j):=
    map_sum (Subalgebra.val (symmetricSubalgebra (Fin N) ℂ)) _ _
  rw [E,grade_select]
  split_ifs <;>simp

/-- Unique finite family decomposition: no extra relation can mix
different protected degrees, and every remaining finite-rank relation
within a grade is precisely the actual measured radical. -/
theorem actual_complete_finite_sum_unique (S T:Finset ℕ) (f g:(j:ℕ)→RealizedProtected N j)
    (H:(∑j∈S,actualGradeEmbed N j (f j))=∑j∈T,actualGradeEmbed N j (g j)) (n:ℕ):
    (if n∈S then f n else 0)=(if n∈T then g n else 0):=by
  have E:=congrArg (fun p=>extractMeasuredGrade p n) H
  simpa only [extract_from_finite_sum] using E

theorem actual_complete_product_of_families (S T:Finset ℕ)
    (f g:(j:ℕ)→RealizedProtected N j):
    (∑i∈S,actualGradeEmbed N i (f i))*(∑j∈T,actualGradeEmbed N j (g j))=
      ∑i∈S,∑j∈T,actualGradeEmbed N (i+j) (realizedProduct (f i) (g j)):=by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  exact (actual_grade_embed_product (f i) (g j)).symm

end AdS4CFT3.M2AllRankMeasuredGraded
