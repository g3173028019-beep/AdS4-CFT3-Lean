import AdS4CFT3.D4VacuumTangentCone
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Arbitrary finite collections of stacks inside one color space

A layout is an explicit bijection from stack/within-stack labels to the
N physical colors. The field assembly preserves all products, adjoints
and raw ABJM equations; restricting a solution to independently assembled
blocks is an exact equivalence for vacuum equations, not an approximation
at second order. Empty cardinalities are allowed without choosing a color. -/
noncomputable section
namespace AdS4CFT3.D4MixedBlockLayout
open Matrix Filter Topology
open ABJM (ColorMatrix threeBracket normalizedPotential)
open D4VacuumMatterVariation (Field Tensor raw tangent)
open D4VacuumTangentCone (IsVelocity HasVelocity)
structure Layout (n:ℕ) where
  count:ℕ
  rank:Fin count→ℕ
  index:(Σc:Fin count,Fin (rank c))≃Fin n
abbrev Slots {n:ℕ} (P:Layout n):=(c:Fin P.count)→ColorMatrix (P.rank c)
abbrev Fields {n:ℕ} (P:Layout n):=(c:Fin P.count)→Field (P.rank c)
def join {n:ℕ} (P:Layout n):Slots P→+*ColorMatrix n :=
  (Matrix.reindexAlgEquiv ℂ ℂ P.index).toRingHom.comp (Matrix.blockDiagonal'RingHom (fun c=>Fin (P.rank c)) ℂ)
def assemble {n:ℕ} (P:Layout n) (Y:Fields P):Field n:=fun a=>join P (fun c=>Y c a)
def restrictMat {n:ℕ} (P:Layout n) (c:Fin P.count) (A:ColorMatrix n):ColorMatrix (P.rank c):=
  A.submatrix (fun i=>P.index ⟨c,i⟩) (fun j=>P.index ⟨c,j⟩)
def restrictField {n:ℕ} (P:Layout n) (Z:Field n):Fields P:=fun c a=>restrictMat P c (Z a)
theorem entry {n:ℕ} (P:Layout n) (A:Slots P) (p q:Σc:Fin P.count,Fin (P.rank c)) :
    join P A (P.index p) (P.index q)=Matrix.blockDiagonal' A p q := by
  change Matrix.blockDiagonal' A (P.index.symm (P.index p)) (P.index.symm (P.index q))=_;simp
theorem inner {n:ℕ} (P:Layout n) (A:Slots P) (c:Fin P.count) (i j:Fin (P.rank c)) :
    join P A (P.index ⟨c,i⟩) (P.index ⟨c,j⟩)=A c i j := by rw [entry,Matrix.blockDiagonal'_apply_eq]
theorem outer {n:ℕ} (P:Layout n) (A:Slots P) {c d:Fin P.count} (h:c≠d)
    (i:Fin (P.rank c)) (j:Fin (P.rank d)) :
    join P A (P.index ⟨c,i⟩) (P.index ⟨d,j⟩)=0 := by rw [entry];apply Matrix.blockDiagonal'_apply_ne _ _ _ h
theorem extract {n:ℕ} (P:Layout n) (Y:Fields P):restrictField P (assemble P Y)=Y := by
  funext c a;ext i j;exact inner P (fun d=>Y d a) c i j
theorem faithful {n:ℕ} (P:Layout n) : Function.Injective (join P) := by
  intro A B e;funext c;ext i j
  simpa only [inner] using congrArg (fun M:ColorMatrix n=>M (P.index ⟨c,i⟩) (P.index ⟨c,j⟩)) e
theorem adj {n:ℕ} (P:Layout n) (A:Slots P) : join P (star A)=star (join P A) := by
  change Matrix.reindexStarAlgEquiv ℂ ℂ P.index (Matrix.blockDiagonal' fun c=>star (A c))=
    star (Matrix.reindexStarAlgEquiv ℂ ℂ P.index (Matrix.blockDiagonal' A))
  simp only [←map_star,Matrix.star_eq_conjTranspose,Matrix.blockDiagonal'_conjTranspose]
theorem triples {n:ℕ} (P:Layout n) (A B C:Slots P) :
    threeBracket (join P A) (join P B) (join P C)=join P (fun c=>threeBracket (A c) (B c) (C c)) := by
  simp only [threeBracket,←adj,←map_mul,←map_sub];rfl
theorem raw_join {n:ℕ} (P:Layout n) (Y:Fields P) (a b c:Fin 4) :
    raw (assemble P Y) a b c=join P (fun k=>raw (Y k) a b c) := triples ..
theorem tangent_join {n:ℕ} (P:Layout n) (Y Z:Fields P) (a b c:Fin 4) :
    tangent (assemble P Y) (assemble P Z) a b c=join P (fun k=>tangent (Y k) (Z k) a b c) := by
  simp only [tangent,assemble,triples,←map_add];rfl
theorem vacuum {n:ℕ} (P:Layout n) (Y:Fields P) :
    normalizedPotential (assemble P Y)=0 ↔ ∀c,normalizedPotential (Y c)=0 := by
  simp only [D4VacuumMatterVariation.raw_zero]
  constructor
  · intro h k;funext a b c
    have e:=congrArg (fun T:Tensor n=>T a b c) h
    change raw (assemble P Y) a b c=0 at e
    rw [raw_join,←map_zero (join P)] at e
    exact congrFun (faithful P e) k
  · intro h;funext a b c;rw [raw_join]
    simp only [h,Pi.zero_apply];apply map_zero
theorem glued_velocity {n:ℕ} (P:Layout n) {f:(c:Fin P.count)→ℝ→Field (P.rank c)}
    {Z:Fields P} (v:∀c,HasVelocity (f c) (Z c)) :
    HasVelocity (fun t=>assemble P (fun c=>f c t)) (assemble P Z) := by
  intro a i j;obtain ⟨⟨k,i⟩,rfl⟩:=P.index.surjective i;obtain ⟨⟨l,j⟩,rfl⟩:=P.index.surjective j
  by_cases e:k=l
  · subst l;simpa only [assemble,inner] using v k a i j
  · simpa only [assemble,outer P _ e] using (hasDerivAt_const (𝕜:=ℝ) 0 (0:ℂ))
theorem glue {n:ℕ} (P:Layout n) (Y Z:Fields P) (h:∀c,IsVelocity (Y c) (Z c)) :
    IsVelocity (assemble P Y) (assemble P Z) := by
  choose f start vel ev using h
  refine ⟨fun t=>assemble P (fun c=>f c t),?_,glued_velocity P vel,?_⟩
  · simp only [start]
  · filter_upwards [Filter.eventually_all.mpr ev] with t all;exact (vacuum ..).mpr all

def sameBlock {n:ℕ} (P:Layout n) (i j:Fin n):Prop:=(P.index.symm i).1=(P.index.symm j).1
instance {n:ℕ} (P:Layout n) (i j:Fin n):Decidable (sameBlock P i j):=inferInstanceAs (Decidable (_=_))
theorem diagonal_cut {n:ℕ} (P:Layout n) (Z:Field n) (a:Fin 4) (i j:Fin n) :
    assemble P (restrictField P Z) a i j=if sameBlock P i j then Z a i j else 0 := by
  obtain ⟨⟨k,i⟩,rfl⟩:=P.index.surjective i;obtain ⟨⟨l,j⟩,rfl⟩:=P.index.surjective j
  by_cases e:k=l
  · subst l;simp only [sameBlock,Equiv.symm_apply_apply,if_true,assemble,inner];rfl
  · simp only [sameBlock,Equiv.symm_apply_apply,if_neg e,assemble,outer P _ e]

end AdS4CFT3.D4MixedBlockLayout
#print axioms AdS4CFT3.D4MixedBlockLayout.glue
#print axioms AdS4CFT3.D4MixedBlockLayout.diagonal_cut
