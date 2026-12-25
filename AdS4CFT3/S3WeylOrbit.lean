import AdS4CFT3.S3WeylJacobian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Finite.Perm
/-! # Global residual gauge orbits of Hermitian constant Coulomb saddles
Every Hermitian saddle meets the Cartan. On the regular locus, the actual
unitary conjugacy orbit has exactly n! ordered Cartan representatives and
its stabilizer consists of diagonal phases. This is a statement about the
finite-dimensional residual gauge action, not a choice of gauge-group volume. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Weyl
open AdS4CFT3.OneLoop.BPS Matrix Complex
open scoped Matrix
def Related {n:ℕ}(s t:Fin n→ℝ) : Prop :=
  ∃U:CM n,U∈unitary (CM n) ∧ U*dmat s=dmat t*U
/-- All constant Hermitian saddles admit a real Cartan representative. -/
theorem hits_gauge_orbit {n:ℕ} {A:CM n}(hA:A.IsHermitian):
    ∃(s:Fin n→ℝ)(U:CM n),U∈unitary (CM n) ∧ A=U*dmat s*Uᴴ := by
  refine ⟨hA.eigenvalues,hA.eigenvectorUnitary,hA.eigenvectorUnitary.property,?_⟩
  exact hA.spectral_theorem.trans (by rfl)
theorem intertwiner_entry {n:ℕ}{s t:Fin n→ℝ}{U:CM n}
    (h:U*dmat s=dmat t*U)(i j:Fin n) :
    U i j=0 ∨ s j=t i := by
  have hh:=congrArg (fun M:CM n=>M i j) h
  simp only [dmat,Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  have hz:U i j*((s j:ℂ)-(t i:ℂ))=0:=by rw [mul_sub,hh,mul_comm];ring
  rcases mul_eq_zero.mp hz with hz|hz
  · exact Or.inl hz
  · exact Or.inr (Complex.ofReal_injective (sub_eq_zero.mp hz))
private theorem col_nonzero {n:ℕ}{U:CM n}(h:U∈unitary (CM n))(j:Fin n) :
    ∃i,U i j≠0 := by
  by_contra! h0
  have hh:=congrArg (fun M:CM n=>M j j) (Unitary.mem_iff.mp h).1
  change (Uᴴ*U) j j=(1:CM n) j j at hh
  simpa [Matrix.mul_apply,h0] using hh
theorem perm_unitary {n:ℕ}(e:Equiv.Perm (Fin n)) :
    e.permMatrix ℂ∈unitary (CM n) := by
  apply Unitary.mem_iff.mpr
  change (e.permMatrix ℂ)ᴴ*e.permMatrix ℂ=1 ∧ e.permMatrix ℂ*(e.permMatrix ℂ)ᴴ=1
  simp only [Matrix.conjTranspose_permMatrix,←Matrix.permMatrix_mul,mul_inv_cancel,inv_mul_cancel,
    Matrix.permMatrix_one,and_self]
private theorem perm_intertwines {n:ℕ}(s:Fin n→ℝ)(e:Equiv.Perm (Fin n)) :
    e.permMatrix ℂ*dmat s=dmat (s ∘ e)*e.permMatrix ℂ := by
  apply Matrix.ext;intro i j
  simp only [dmat,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply,Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_some_iff]
  by_cases h:e i=j <;> simp [h]
/-- The genuine U(n) equivalence relation restricts exactly to the action of
the full Weyl group, with no a priori simplicity requirement on the second representative. -/
theorem related_iff_permutation {n:ℕ}{s t:Fin n→ℝ}(hs:Function.Injective s):
    Related s t ↔ ∃e:Equiv.Perm (Fin n),t=s ∘ e := by
  constructor
  · rintro ⟨U,hU,h⟩
    choose f hf using col_nonzero hU
    have hsf:∀j,s j=t (f j):=fun j=>(intertwiner_entry h (f j) j).resolve_left (hf j)
    have hfi:Function.Injective f:=by intro i j hij;apply hs;rw [hsf i,hsf j,hij]
    let E:Equiv.Perm (Fin n):=Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    refine ⟨E.symm,?_⟩
    funext j;change t j=s (E.symm j)
    rw [hsf];exact congrArg t (E.apply_symm_apply j).symm
  · rintro ⟨e,rfl⟩;exact ⟨e.permMatrix ℂ,perm_unitary e,perm_intertwines s e⟩
theorem ordered_representatives {n:ℕ}{s:Fin n→ℝ}(hs:Function.Injective s):
    {t:Fin n→ℝ| Related s t}.ncard=n.factorial := by
  have he:{t:Fin n→ℝ|Related s t}=Set.range (fun e:Equiv.Perm (Fin n)=>s ∘ e) := by
    ext t;rw [Set.mem_setOf_eq,related_iff_permutation hs];exact exists_congr (fun e=>eq_comm)
  rw [he,Set.ncard_range_of_injective]
  · simp [Fintype.card_perm]
  · intro e f h;apply Equiv.ext;intro i;exact hs (congrFun h i)
/-- At a simple diagonal the residual connected stabilizer is precisely the torus. -/
theorem stabilizer_diagonal {n:ℕ}{s:Fin n→ℝ}(hs:Function.Injective s){U:CM n}
    (hU:U∈unitary (CM n)) :
    U*dmat s=dmat s*U ↔ ∃z:Fin n→ℂ,(∀i,star (z i)*z i=1) ∧ U=Matrix.diagonal z := by
  constructor
  · intro hc
    have hd:U=Matrix.diagonal (fun i=>U i i):=by
      apply Matrix.ext;intro i j
      by_cases h:i=j
      · subst j;simp
      · rw [Matrix.diagonal_apply_ne _ h]
        exact (intertwiner_entry hc i j).resolve_right (fun hh=>h (hs hh).symm)
    refine ⟨fun i=>U i i,?_,hd⟩
    intro i
    have h:=congrArg (fun M:CM n=>M i i) (Unitary.mem_iff.mp hU).1
    change (Uᴴ*U) i i=(1:CM n) i i at h
    conv at h => lhs;rw [hd,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    simpa using h
  · rintro ⟨z,_,rfl⟩;simp [dmat,Matrix.diagonal_mul_diagonal,mul_comm]
theorem regular_jacobian {n:ℕ}(s:Fin n→ℝ) :
    LinearMap.det (fderiv ℝ (chart s) 0).toLinearMap≠0 ↔ Function.Injective s := by
  rw [chart_det,←root_product,pow_ne_zero_iff (by decide : 2≠0),Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hij'|hc|hji'
    · exact False.elim (h ⟨i,j,hij'⟩ (Finset.mem_univ _) (sub_eq_zero.mpr hij.symm))
    · exact hc
    · exact False.elim (h ⟨j,i,hji'⟩ (Finset.mem_univ _) (sub_eq_zero.mpr hij))
  · intro hs r _
    exact sub_ne_zero.mpr (fun hh=>r.2.property.ne (hs hh).symm)
theorem gauge_invariant_cs {n:ℕ}(k:ℝ){U:CM n}(hU:U∈unitary (CM n))(A:CM n):
    csSaddle k (U*A*Uᴴ)=csSaddle k A := by
  have hu:Uᴴ*U=1:=(Unitary.mem_iff.mp hU).1
  rw [csSaddle_eq,csSaddle_eq]
  congr 1
  calc
    _ = (U*(A*A)*Uᴴ).trace := by
      congr 1
      calc
        (U*A*Uᴴ)*(U*A*Uᴴ) = U*(A*((Uᴴ*U)*(A*Uᴴ))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hu,one_mul];simp only [Matrix.mul_assoc]
    _ = (Uᴴ*(U*(A*A))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [←mul_assoc,hu,one_mul]
#print axioms hits_gauge_orbit
#print axioms ordered_representatives
#print axioms stabilizer_diagonal
#print axioms regular_jacobian
end AdS4CFT3.OneLoop.Weyl
