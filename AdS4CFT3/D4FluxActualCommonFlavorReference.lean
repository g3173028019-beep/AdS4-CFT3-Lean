import AdS4CFT3.D4FluxActualReferenceRatioTrace

/-! # Common reference-flavor chart on every nonzero-brane vacuum stratum

For any finite collection of nonzero four-component Cartan rows,
there is a common flavor polarization t such that every row's
linear pencil Σ t_a z_{i,a} is nonzero. This is proved by the
nonzero product of genuine linear polynomials and the infinitude of
ℂ; it does not exclude coincident rows or choose a special generic
ordering. The corresponding actual color matrix pencil is invertible
on the entire gauge orbit of that diagonal tuple. Conversely, a
zero Cartan row makes every such reference pencil singular.
This identifies the exact coverage and excluded zero-brane strata
of the local non-diagonal trace dictionary. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCommonFlavorReference
open Matrix MvPolynomial
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters colorAction)
open D4FluxActualReferenceRatioTrace (UnitMat)
def linearReference (z:Fin 4→ℂ):MvPolynomial (Fin 4) ℂ:=
  ∑a:Fin 4,C (z a)*X a
def referenceValue (t z:Fin 4→ℂ):ℂ:=∑a:Fin 4,t a*z a
theorem reference_eval (t z:Fin 4→ℂ):eval t (linearReference z)=referenceValue t z:=by
  simp only [linearReference,map_sum,map_mul,eval_C,eval_X,referenceValue]
  apply Finset.sum_congr rfl;intro a _;ring
theorem reference_nonzero (z:Fin 4→ℂ) (H:∃a,z a≠0):linearReference z≠0:=by
  classical
  obtain ⟨a,A⟩:=H
  intro E
  have L:=congrArg (eval (fun b:Fin 4=>if b=a then 1 else 0)) E
  rw [reference_eval,map_zero] at L
  simp [referenceValue,Finset.sum_ite_eq'] at L
  exact A L
theorem exists_common_polarization {n:ℕ} (z:Fin n→Fin 4→ℂ)
    (h:∀i:Fin n,∃a,z i a≠0):
    ∃t:Fin 4→ℂ,∀i:Fin n,referenceValue t (z i)≠0:=by
  classical
  let P:MvPolynomial (Fin 4) ℂ:=∏i:Fin n,linearReference (z i)
  have Z:P≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>reference_nonzero _ (h i))
  by_contra! H
  apply Z
  apply MvPolynomial.funext;intro t
  obtain ⟨i,I⟩:=H t
  dsimp [P]
  rw [map_prod,map_zero]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rwa [reference_eval]
theorem common_polarization_iff {n:ℕ} (z:Fin n→Fin 4→ℂ):
    (∃t:Fin 4→ℂ,∀i:Fin n,referenceValue t (z i)≠0)↔
      ∀i:Fin n,∃a,z i a≠0:=by
  constructor
  · rintro ⟨t,H⟩ i
    by_contra! Z
    exact H i (by simp [referenceValue,Z])
  · exact exists_common_polarization z
def pencil {n:ℕ} (t:Fin 4→ℂ) (A:Letters n):Mat n:=∑a:Fin 4,t a • A a
theorem pencil_covariance {n:ℕ} (t:Fin 4→ℂ) (A:Letters n) (U W:Mat n):
    pencil t (colorAction U W A)=U*pencil t A*W:=by
  unfold pencil colorAction
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  rw [mul_smul_comm,smul_mul_assoc]
theorem diagonal_pencil {n:ℕ} (z:Fin n→Fin 4→ℂ) (t:Fin 4→ℂ):
    pencil t (diagonalLetters z)=diagonal (fun i=>referenceValue t (z i)):=by
  apply Matrix.ext;intro i j
  by_cases H:i=j
  · subst j;simp [pencil,diagonalLetters,referenceValue,Matrix.sum_apply,Matrix.diagonal_apply]
  · simp [pencil,diagonalLetters,referenceValue,Matrix.sum_apply,Matrix.diagonal_apply,H]
theorem pencil_diag_det {n:ℕ} (t:Fin 4→ℂ) (z:Fin n→Fin 4→ℂ):
    (pencil t (diagonalLetters z)).det=∏i:Fin n,referenceValue t (z i):=by
  rw [diagonal_pencil,det_diagonal]
theorem gauge_orbit_reference_iff {n:ℕ} (U W:UnitMat n) (z:Fin n→Fin 4→ℂ):
    (∃t:Fin 4→ℂ,IsUnit (pencil t (colorAction U.val W.val (diagonalLetters z))))↔
      ∀i:Fin n,∃a,z i a≠0:=by
  rw [←common_polarization_iff]
  constructor
  · rintro ⟨t,H⟩
    refine ⟨t,?_⟩
    have Z: (pencil t (colorAction U.val W.val (diagonalLetters z))).det≠0:=
      ((Matrix.isUnit_iff_isUnit_det _).mp H).ne_zero
    rw [pencil_covariance,det_mul,det_mul,pencil_diag_det] at Z
    have E: (∏i:Fin n,referenceValue t (z i))≠0:=by
      intro L;apply Z;rw [L,mul_zero,zero_mul]
    exact fun i=>(Finset.prod_ne_zero_iff.mp E) i (Finset.mem_univ _)
  · rintro ⟨t,H⟩
    refine ⟨t,?_⟩
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [isUnit_iff_ne_zero,pencil_covariance,det_mul,det_mul,pencil_diag_det]
    exact mul_ne_zero (mul_ne_zero (Matrix.isUnits_det_units U).ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun _ _=>H _))) (Matrix.isUnits_det_units W).ne_zero
end AdS4CFT3.D4FluxActualCommonFlavorReference
#print axioms AdS4CFT3.D4FluxActualCommonFlavorReference.exists_common_polarization
#print axioms AdS4CFT3.D4FluxActualCommonFlavorReference.gauge_orbit_reference_iff
