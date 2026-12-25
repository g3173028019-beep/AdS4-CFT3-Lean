import AdS4CFT3.D4VacuumSpectralColorTags

/-! # A genuine nonabelian color singlet for a monopole string pair

In the one-site integral GNO sector let P and Q project onto the occupied
lines of the left and right color spaces. A and B are opposite quiver arrows.
Tr(P A (1−Q) B) contracts the *entire* unoccupied color space, rather than
calling a fixed color component a singlet. It is invariant under independent
changes of full U(N) frames when flux projectors transform covariantly.
In a frame adapted to the monopole one recovers the familiar sum of
A₁ᵢBᵢ₁, i≠1. The actual monopole and its kM diagonal letters are separate
background data; the pair is not asserted to be a primary on its own. -/
noncomputable section
namespace AdS4CFT3.D4FluxSingleStringColor
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4VacuumSpectralColorTags (hadj projector adjMap)
def contraction {n:ℕ} (P Q A B:ColorMatrix n):ℂ:=(P*A*(1-Q)*B).trace

theorem compose {n:ℕ} (U V W:UN n) (A B:ColorMatrix n) :
    bifundamental (U,V) A*bifundamental (V,W) B=bifundamental (U,W) (A*B) := by
  unfold bifundamental
  calc
    _=U.val*A*(star V.val*V.val)*B*star W.val:=by simp only [mul_assoc]
    _=_:=by simp only [Matrix.UnitaryGroup.star_mul_self,mul_one,mul_assoc]
theorem complement {n:ℕ} (U:UN n) (Q:ColorMatrix n) : 1-hadj U Q=hadj U (1-Q) := by
  change 1-adjMap U Q=adjMap U (1-Q)
  rw [map_sub];change _=hadj U 1-hadj U Q;rw [D4VacuumSpectralColorTags.hadj_one];rfl
theorem trace_basis {n:ℕ} (U:UN n) (A:ColorMatrix n) : (bifundamental (U,U) A).trace=A.trace := by
  rw [bifundamental,Matrix.trace_mul_cycle,Matrix.UnitaryGroup.star_mul_self,one_mul]
theorem invariant {n:ℕ} (U V:UN n) (P Q A B:ColorMatrix n) :
    contraction (hadj U P) (hadj V Q) (bifundamental (U,V) A) (bifundamental (V,U) B)=
      contraction P Q A B := by
  rw [contraction,complement]
  change (bifundamental (U,U) P*bifundamental (U,V) A*bifundamental (V,V) (1-Q)*bifundamental (V,U) B).trace=_
  rw [compose,compose,compose,trace_basis];rfl
theorem residual {n:ℕ} {U V:UN n} {P Q:ColorMatrix n} (h:hadj U P=P) (j:hadj V Q=Q)
    (A B:ColorMatrix n) :
    contraction P Q (bifundamental (U,V) A) (bifundamental (V,U) B)=contraction P Q A B := by
  simpa only [h,j] using invariant U V P Q A B

theorem complement_diagonal {n:ℕ} (j:Fin n) :
    1-projector j=diagonal (fun c:Fin n=>if c=j then (0:ℂ) else 1) := by
  ext a b
  by_cases eq:a=b
  · subst b;by_cases aj:a=j <;> simp [projector,aj]
  · simp [projector,Matrix.one_apply_ne eq,Matrix.diagonal_apply_ne _ eq]
theorem block_entries {n:ℕ} (h j:Fin n) (A:ColorMatrix n) (c d:Fin n) :
    (projector h*A*(1-projector j)) c d=(if c=h then (if d=j then 0 else A h d) else 0) := by
  rw [complement_diagonal];by_cases a:c=h <;> by_cases b:d=j <;>
    simp [projector,Matrix.mul_diagonal,Matrix.diagonal_mul,a,b]
theorem component_sum {n:ℕ} (h j:Fin n) (A B:ColorMatrix n) :
    contraction (projector h) (projector j) A B=∑v:Fin n,if v=j then 0 else A h v*B v h := by
  have e (c:Fin n):(projector h*A*(1-projector j)*B) c c=
     if c=h then (∑v:Fin n,if v=j then 0 else A h v*B v h) else 0:=by
    rw [Matrix.mul_apply];simp_rw [block_entries]
    by_cases ch:c=h
    · subst c;simp [ite_mul]
    · simp [ch]
  simp only [contraction,Matrix.trace,Matrix.diag,e];simp
theorem single_pair {n:ℕ} (h j i:Fin n) (ij:i≠j) (a b:ℂ) :
    contraction (projector h) (projector j) (Matrix.single h i a) (Matrix.single i h b)=a*b := by
  rw [component_sum]
  rw [Finset.sum_eq_single i]
  · simp [ij]
  · intro v _ vi;rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm vi)]
    simp
  · simp
theorem oriented_product {n:ℕ} (P Q A B:ColorMatrix n) (a b:ℂ) :
    contraction P Q (a • A) (b • B)=(a*b)*contraction P Q A B := by
  simp only [contraction,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul];ring

/-- This gauge-frame identity works for each independent point/mode of
    the two opposite fields; it does not identify a fixed color j as a
    physical quantum label under the U(N−1) spectator group. -/
theorem transported_nonzero {n:ℕ} (U V:UN n) (h j i:Fin n) (ij:i≠j) {a b:ℂ} (ha:a≠0) (hb:b≠0) :
    contraction (hadj U (projector h)) (hadj V (projector j))
      (bifundamental (U,V) (Matrix.single h i a)) (bifundamental (V,U) (Matrix.single i h b))≠0 := by
  rw [invariant,single_pair h j i ij];exact mul_ne_zero ha hb

end AdS4CFT3.D4FluxSingleStringColor
#print axioms AdS4CFT3.D4FluxSingleStringColor.invariant
#print axioms AdS4CFT3.D4FluxSingleStringColor.transported_nonzero
