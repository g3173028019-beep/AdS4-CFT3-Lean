import AdS4CFT3.ABJMHilbert
import AdS4CFT3.D4FluxHolomorphicGNOStacks

/-! # Polarized nonabelian monopole eigenvalue polynomial and its Weyl orbit

Positive integer GNO labels and level k give determinant powers on the
residual matrix blocks. Restricting this actual product to simultaneous
diagonals yields precisely the ordered eigenvalue monomial of degree
kΣm_i. Its Weyl completion, with each distinct monomial appearing once
even for repeated magnetic charges, is a nonzero honest degree-kΣm_i
function on the finite-N symmetric-product vacuum. Here positive means
nonnegative labels and a nonzero positive level; zero fluxes are allowed.
This identifies the classical eigenvalue representative, not the full
quantum multiplication of putative disorder insertions. -/
noncomputable section
namespace AdS4CFT3.D4FluxSingleFlavorWeylOrbit
open Matrix Complex
open ABJM ABJM.Hilbert
open D4MixedBlockLayout (Layout Slots)
open D4FluxHolomorphicGNOStacks (Diags D weights)
abbrev Profile (N:ℕ):=Fin N→ℕ
def electric {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4):Exp N:=
  Finsupp.equivFunOnFinite.symm (fun ia:Slot N=>if ia.2=a then k*m ia.1 else 0)
@[simp] theorem entry {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4) (i:Fin N) (b:Fin 4):
    electric k m a (i,b)=if b=a then k*m i else 0 := rfl
def degree {N:ℕ} (k:ℕ) (m:Profile N):ℕ:=k*(∑i,m i)
theorem row_charge {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4) (i:Fin N):
    rowWeight (row (electric k m a) i)=k*m i := by simp [rowWeight,Hilbert.row]
def good {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4):Good N k (degree k m):=
  ⟨electric k m a,by
    constructor
    · rw [←sum_row_weights];simp [row_charge,degree,Finset.mul_sum]
    · intro i;rw [row_charge];exact dvd_mul_right k _⟩
def monomial {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4):Polys N:=
  MvPolynomial.monomial (electric k m a) 1
theorem cartan {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4) (v:Slot N→ℂ):
    MvPolynomial.eval v (monomial k m a)=∏i:Fin N,(v (i,a))^(k*m i) := by
  unfold monomial;rw [MvPolynomial.eval_monomial,one_mul,
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl;intro i _
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ h;simp [h]
  · simp
def profile {N:ℕ} (P:Layout N) (m:Fin P.count→ℕ):Profile N:=fun i=>m (P.index.symm i).1
/-- Relative nonabelian invariant and the ordered Cartan monomial have
    equal values, including loci with zero diagonal entries. -/
theorem determinants {N:ℕ} (P:Layout N) (k:ℕ) (m:Fin P.count→ℕ) (a:Fin 4) (v:Slot N→ℂ):
    weights P (fun c=>k*m c) (D P (fun t=>v (P.index t,a)))=
    MvPolynomial.eval v (monomial k (profile P m) a) := by
  rw [cartan,←Equiv.prod_comp P.index (fun i=>(v (i,a))^(k*profile P m i)),Fintype.prod_sigma]
  unfold weights;apply Finset.prod_congr rfl;intro c _
  simp [D,Matrix.det_diagonal,Finset.prod_pow,profile]
theorem label_iff {N:ℕ} (k:ℕ) [NeZero k] (m p:Profile N) (a:Fin 4):
    labels (electric k m a)=labels (electric k p a) ↔ ∃π:Equiv.Perm (Fin N),∀i,m i=p (π i) := by
  change forgetOrdering _=forgetOrdering _ ↔ _
  rw [forgetOrdering_eq_iff]
  constructor
  · rintro ⟨π,h⟩;refine ⟨π,fun i=>?_⟩
    have z:=congrArg rowWeight (h i);rw [row_charge,row_charge] at z
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) z
  · rintro ⟨π,h⟩;refine ⟨π,fun i=>?_⟩
    funext b;simp [Hilbert.row,h i]
def symmetrized {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4):vacuumGradedPiece N k (degree k m):=by
  classical
  let F:Patterns N k (degree k m)→ℂ:=fun u=>if u=pattern (good k m a) then 1 else 0
  exact ⟨orbitSynthesis N k (degree k m) F,⟨F,rfl⟩⟩
theorem support {N:ℕ} (k:ℕ) (m:Profile N) (a:Fin 4) (e:Exp N):
    (symmetrized k m a).val.coeff e=if labels e=labels (electric k m a) then 1 else 0 := by
  classical
  by_cases h:Allowed k (degree k m) e
  · let E:Good N k (degree k m):=⟨e,h⟩
    change (orbitSynthesis N k (degree k m) _).coeff E.val=_
    rw [coeff_synthesis_good]
    simp only [Subtype.ext_iff,pattern];rfl
  · change (orbitSynthesis N k (degree k m) _).coeff e=_
    rw [coeff_synthesis_bad _ _ h,if_neg]
    intro eq;exact h ((allowed_labels eq).mpr (good k m a).property)
theorem actual_nonzero {N:ℕ} (k:ℕ) [NeZero k] (m:Profile N) (a:Fin 4):
    vacuumFunctions N k (degree k m) (symmetrized k m a)≠0 := by
  intro eq
  have v:symmetrized k m a=0:=(vacuumFunctions_injective ..) (by simpa using eq)
  have c:=congrArg (fun F:vacuumGradedPiece N k (degree k m)=>F.val.coeff (electric k m a)) v
  change (symmetrized k m a).val.coeff (electric k m a)=(0:Polys N).coeff _ at c
  simp [support] at c
end AdS4CFT3.D4FluxSingleFlavorWeylOrbit
#print axioms AdS4CFT3.D4FluxSingleFlavorWeylOrbit.determinants
#print axioms AdS4CFT3.D4FluxSingleFlavorWeylOrbit.actual_nonzero
