import AdS4CFT3.D4VacuumSeparatingFlavorSmear
import AdS4CFT3.D4VacuumEdgeTorus

/-! # Why coincident colors cannot be picked out by another invariant scalar

The loss of individual matrix readouts at an enhanced vacuum is not a defect
of spectral interpolation. An actual residual biunitary transformation
interchanges phase-aligned colors while keeping the vacuum fixed. Consequently
every invariant function has identical full, finite-amplitude responses on
the interchanged excitations, up to their prescribed phase. No polynomial,
smoothness or perturbative assumption enters. -/
noncomputable section
namespace AdS4CFT3.D4VacuumEnhancedColorIndistinguishability
open Matrix
open ABJM (UN ColorMatrix phaseUnitary permUnitary)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumMatterVariation (Field)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumEdgeTorus (Invariant)
def lift {n : ℕ} (g:Fin n→Circle) (π:Equiv.Perm (Fin n)):UN n×UN n :=
  (phaseUnitary g*permUnitary π,permUnitary π)
theorem perm_entries {n : ℕ} (π:Equiv.Perm (Fin n)) (M:ColorMatrix n) (p q:Fin n) :
    ((permUnitary π).val*M*star (permUnitary π).val) p q=M (π p) (π q) := by
  change ((π.toPEquiv.toMatrix : ColorMatrix n)*M*(π.permMatrix ℂ).conjTranspose) p q=_
  rw [Matrix.conjTranspose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv];rfl
theorem acts {n : ℕ} (g:Fin n→Circle) (π:Equiv.Perm (Fin n)) (Y:Field n) (a:Fin 4) (p q:Fin n) :
    transform (lift g π) Y a p q=(g p:ℂ)*Y a (π p) (π q) := by
  change ((phaseUnitary g).val*(permUnitary π).val*Y a*star (permUnitary π).val) p q=_
  rw [show (phaseUnitary g).val*(permUnitary π).val*Y a*star (permUnitary π).val=
    (phaseUnitary g).val*((permUnitary π).val*Y a*star (permUnitary π).val) by simp only [mul_assoc]]
  rw [phaseUnitary,Matrix.diagonal_mul,perm_entries]
theorem stabilizes {n : ℕ} {g:Fin n→Circle} {π:Equiv.Perm (Fin n)} (v:Fin n→V)
    (h:∀p,g p • v (π p)=v p) : transform (lift g π) (diagonalField v)=diagonalField v := by
  funext a;ext p q;rw [acts]
  by_cases e:p=q
  · subst q;simp only [diagonalField,Matrix.diagonal_apply_eq];exact congrFun (h p) a
  · simp [diagonalField,Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ (π.injective.ne e)]
def phases {n : ℕ} (i j:Fin n) (c:Circle) (p:Fin n):Circle :=
  if p=i then c else if p=j then c⁻¹ else 1
theorem alignment {n : ℕ} {v:Fin n→V} {i j:Fin n} (h:gap (v i) (v j)=0) :
    ∃c:Circle,c • v j=v i := by
  apply ABJM.scalar_gram_phase
  have g: D4VacuumSeparatingFlavorSmear.gram (v i)=D4VacuumSeparatingFlavorSmear.gram (v j):=
    (D4VacuumSeparatingFlavorSmear.gram_iff ..).mpr ((D4CollectiveHiggsGram.signature ..).mp h)
  intro a b;simpa only [D4VacuumSeparatingFlavorSmear.gram,mul_comm] using congrFun (congrFun g b) a

theorem swap_fixed {n : ℕ} {v:Fin n→V} {i j:Fin n} (ne:i≠j) {c:Circle} (h:c • v j=v i) :
    transform (lift (phases i j c) (Equiv.swap i j)) (diagonalField v)=diagonalField v := by
  apply stabilizes;intro p;by_cases a:p=i
  · subst p;simpa [phases] using h
  · by_cases b:p=j
    · subst p;have rev:=congrArg (fun z:V=>c⁻¹ • z) h
      simp only [inv_smul_smul] at rev
      simpa [phases,a] using rev.symm
    · simp [phases,a,b,Equiv.swap_apply_of_ne_of_ne a b]

def arrow {n : ℕ} (i k:Fin n) (x:V):Field n:=fun a p q=>if p=i ∧ q=k then x a else 0
theorem arrow_covariant {n : ℕ} (g:Fin n→Circle) (π:Equiv.Perm (Fin n)) (i k:Fin n) (x:V) :
    transform (lift g π) (arrow i k x)=arrow (π.symm i) (π.symm k) (g (π.symm i) • x) := by
  funext a;ext p q;rw [acts]
  by_cases P:p=π.symm i
  · subst p;by_cases Q:q=π.symm k
    · subst q;simp [arrow];rfl
    · have Q':π q≠k:=fun h=>Q (π.eq_symm_apply.mpr h)
      simp [arrow,Q,Q']
  · have P':π p≠i:=fun h=>P (π.eq_symm_apply.mpr h)
    simp [arrow,P,P']

/-- The external endpoint k lies outside the swapped pair. The entire source
on i→k has the same neutral readout as the j→k source with its compensating
phase, including if that external stack is itself degenerate. -/
theorem indistinguishable {n : ℕ} (v:Fin n→V) {i j k:Fin n} (ne:i≠j) (ki:k≠i) (kj:k≠j)
    (enhanced:gap (v i) (v j)=0) :
    ∃c:Circle,c • v j=v i ∧ ∀ {A:Type*} (O:Field n→A),Invariant O → ∀ (x:V) (t:ℝ),
      O (diagonalField v+t • arrow i k x)=O (diagonalField v+t • arrow j k (c⁻¹ • x)) := by
  obtain ⟨c,h⟩:=alignment enhanced
  refine ⟨c,h,?_⟩;intro A O inv x t
  have e:=inv (lift (phases i j c) (Equiv.swap i j)) (diagonalField v+t • arrow i k x)
  rw [D4VacuumEdgeTorus.transform_line,swap_fixed ne h,arrow_covariant] at e
  simpa only [Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ki kj,
    phases,if_neg ne.symm,if_true] using e.symm

end AdS4CFT3.D4VacuumEnhancedColorIndistinguishability
#print axioms AdS4CFT3.D4VacuumEnhancedColorIndistinguishability.indistinguishable
