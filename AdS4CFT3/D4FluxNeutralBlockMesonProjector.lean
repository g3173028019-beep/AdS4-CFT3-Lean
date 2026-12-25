import AdS4CFT3.D4FluxNeutralBlockBilinearWard

/-! # Unique finite-rank neutral-block meson of fixed flavors

A tracial functional on the full complex matrix algebra has no
off-diagonal matrix-unit components and takes the same value on
every diagonal unit. Consequently every *genuine* compact-gauge
invariant bilinear is a unique scalar multiple of tr(AB) as long as
the zero-flux block is occupied. Its multiplicity does not grow
with the number of colors in that block. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralBlockMesonProjector
open Matrix Module
open ABJM (ColorMatrix bifundamental)
open D4FluxNeutralBlockBilinearWard (Bilinear invariant contracted cyclic)
def unit {n:ℕ} (i j:Fin n):ColorMatrix n:=Matrix.single i j 1
theorem off_diagonal {n:ℕ} {F:Bilinear n} (h:invariant F) {i j:Fin n} (e:i≠j):F 1 (unit i j)=0 := by
  have q:=cyclic h (unit i i) (unit i j)
  simpa [unit,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e)] using q
theorem same_diagonal {n:ℕ} {F:Bilinear n} (h:invariant F) (i j:Fin n):F 1 (unit i i)=F 1 (unit j j) := by
  simpa [unit] using cyclic h (unit i j) (unit j i)
theorem matrix_expansion {n:ℕ} (A:ColorMatrix n):A=∑i,∑j,A i j •unit i j := by
  simpa [unit,Matrix.smul_single] using (Matrix.matrix_eq_sum_single A)
theorem functional {n:ℕ} {F:Bilinear n} (h:invariant F) (c:Fin n) (A:ColorMatrix n):
    F 1 A=F 1 (unit c c)*A.trace := by
  calc F 1 A=∑i,∑j,A i j*F 1 (unit i j):=by
         conv_lhs=>rw [matrix_expansion A]
         simp [map_sum,map_smul]
       _=∑i,A i i*F 1 (unit c c):=by
         apply Finset.sum_congr rfl;intro i _
         rw [Finset.sum_eq_single i,same_diagonal h i c]
         · intro j _ hj;rw [off_diagonal h (Ne.symm hj),mul_zero]
         · simp
       _=F 1 (unit c c)*A.trace:=by rw [←Finset.sum_mul,mul_comm];rfl
theorem projected {n:ℕ} {F:Bilinear n} (h:invariant F) (c:Fin n) (A B:ColorMatrix n):
    F A B=F 1 (unit c c)*(A*B).trace:=(contracted h A B).trans (functional h c (A*B))
theorem trace_invariant {n:ℕ} (U V:ABJM.UN n) (A B:ColorMatrix n):
    (bifundamental (U,V) A*bifundamental (V,U) B).trace=(A*B).trace := by
  have u:star U.val*U.val=1:=U.property.1
  have v:star V.val*V.val=1:=V.property.1
  change (U.val*A*star V.val*(V.val*B*star U.val)).trace=_
  calc
    _=(U.val*(A*(star V.val*V.val)*B)*star U.val).trace:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [v,Matrix.mul_one,Matrix.trace_mul_cycle,u,Matrix.one_mul]
theorem unique {n:ℕ} (i:Fin n) (F:Bilinear n):invariant F ↔ ∃!c:ℂ,∀A B,F A B=c*(A*B).trace := by
  constructor
  · intro h;refine ⟨F 1 (unit i i),projected h i,?_⟩
    intro c hc;have q:=hc 1 (unit i i);simpa [unit] using q.symm
  · rintro ⟨c,h,_⟩ U V A B;rw [h,h,trace_invariant]
def meson (n:ℕ):Bilinear n where
  toFun A:=
    {toFun:=fun B=>(A*B).trace
     map_add':=fun B C=>by simp [Matrix.mul_add]
     map_smul':=fun a B=>by simp [Matrix.mul_smul]}
  map_add' A B:=by apply LinearMap.ext;intro C;simp [Matrix.add_mul]
  map_smul' a A:=by apply LinearMap.ext;intro C;simp [Matrix.smul_mul]
theorem meson_law (n:ℕ):invariant (meson n):=fun U V A B=>trace_invariant U V A B
theorem meson_nonzero {n:ℕ} (i:Fin n):meson n≠0 := by
  intro h
  have E:=congrArg (fun F:Bilinear n=>F 1 (unit i i)) h
  change ((1:ColorMatrix n)*unit i i).trace=0 at E
  simpa [unit] using E
end AdS4CFT3.D4FluxNeutralBlockMesonProjector
#print axioms AdS4CFT3.D4FluxNeutralBlockMesonProjector.unique
