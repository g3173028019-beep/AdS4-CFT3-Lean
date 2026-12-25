import AdS4CFT3.D4FluxAbelianIndexOneLoop
import Mathlib.RingTheory.PowerSeries.Basic

/-! # A cutoff-independent formal ordinary superconformal index

A shell constructed at cutoff D≥d gives exactly the same dth signed
character for all D. Both shells are identified with the *same*
Pauli-allowed finite-support global state and its holonomy/flavor
weight. Thus the coefficientwise infinite derivative determinant
exists as a formal power series, without an assertion of trace
convergence at arbitrary numerical fugacities. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianIndexAdicLimit
open D4FluxAbelianAllOrderFock
open D4FluxAbelianIndexOneLoop
open RankOneBF (T ch)
abbrev ShellAt (D d:ℕ):= {v:State D //degree v=d}
def compare {d D:ℕ} (H:d≤D):ShellAt D d ≃ globalShell d where
  toFun u:=⟨construct u.val,(physical_energy _).trans u.property,physical_pauli _⟩
  invFun f:=⟨encode (f.property.1.le.trans H) f.property.2,by rw [←physical_energy,complete,f.property.1]⟩
  left_inv u:=by apply Subtype.ext;apply unique D;exact complete ((((physical_energy u.val).trans u.property).le).trans H) (physical_pauli u.val)
  right_inv f:=Subtype.ext (complete (f.property.1.le.trans H) f.property.2)
def ampGlobal (f:Global) (r s:ℂ) (x:T):ℂ:=f.prod (fun a n=>(amp a r s x)^n)
theorem identical {D:ℕ} (v:State D) (r s:ℂ) (x:T):
    ampGlobal (construct v) r s x=sign v*spin r s v*ch (electric v) x := by
  classical
  let S:Finset Atom:=Finset.univ.image (includeAtom (d:=D))
  have incl:(construct v).support⊆S:=by
    intro a ha
    have t:a.2.2.2≤D/4:=by by_contra! b;exact Finsupp.mem_support_iff.mp ha (outside v a b)
    exact Finset.mem_image.mpr ⟨(a.1,a.2.1,a.2.2.1,⟨a.2.2.2,by omega⟩),Finset.mem_univ _,rfl⟩
  change (∏a∈(construct v).support,amp a r s x^construct v a)=_
  rw [Finset.prod_subset incl (by intro a _ ha;simp [Finsupp.notMem_support_iff.mp ha])]
  dsimp [S];rw [Finset.prod_image include_injective.injOn];simp only [at_entry];exact amp_product v r s x
theorem all_coefficients (D d:ℕ) (r s:ℂ) (x:T):
    (determinant D r s x).coeff d=∑v:ShellAt D d,ampGlobal (construct v.val) r s x := by
  classical
  rw [expand,Polynomial.finsetSum_coeff];simp only [Polynomial.coeff_C_mul_X_pow]
  rw [show (∑v:State D,if d=degree v then sign v*spin r s v*ch (electric v) x else 0)=
    ∑v∈Finset.univ.filter (fun v:State D=>degree v=d),ampGlobal (construct v) r s x by
      rw [Finset.sum_filter];simp only [identical];simp [eq_comm]]
  apply Finset.sum_subtype;simp
theorem stable {D d:ℕ} (H:d≤D) (r s:ℂ) (x:T):
    (determinant D r s x).coeff d=(determinant d r s x).coeff d := by
  classical
  rw [all_coefficients,all_coefficients]
  let e:ShellAt D d ≃ShellAt d d:=(compare H).trans (compare (le_refl d)).symm
  apply Fintype.sum_equiv e;intro v
  have eq:(compare (le_refl d)) (e v)=(compare H) v:=(compare (le_refl d)).apply_symm_apply _
  have c:construct (e v).val=construct v.val:=congrArg (fun f:globalShell d=>f.val) eq
  rw [c]
def ordinary (r s:ℂ) (x:T):PowerSeries ℂ:=PowerSeries.mk (fun d=>(determinant d r s x).coeff d)
theorem formal_limit {D d:ℕ} (H:d≤D) (r s:ℂ) (x:T):
    PowerSeries.coeff d (ordinary r s x)=(determinant D r s x).coeff d := by
  simpa [ordinary] using (stable H r s x).symm
end AdS4CFT3.D4FluxAbelianIndexAdicLimit
#print axioms AdS4CFT3.D4FluxAbelianIndexAdicLimit.formal_limit
