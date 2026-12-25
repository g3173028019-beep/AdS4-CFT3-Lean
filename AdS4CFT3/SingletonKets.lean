import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
/-! A common finite-particle domain, embedded in genuine ℓ². Operators
are first specified on normalized kets, then extended linearly; any
adjoint identity follows from the ket matrix elements. No boundedness
of creation/annihilation operators is imposed. -/
noncomputable section
namespace AdS4CFT3.SingletonKets
open Module Finsupp
open scoped ComplexConjugate ENNReal
abbrev Ket (I:Type*) := I→₀ℂ
abbrev Hilb (I:Type*) := lp (fun _:I=>ℂ) 2
def ket {I:Type*} (i:I) : Ket I := Finsupp.single i 1
def fromKet {I E:Type*} [AddCommMonoid E] [Module ℂ E] (f:I→E) : Ket I→ₗ[ℂ]E :=
  Finsupp.linearCombination ℂ f
@[simp] theorem fromKet_apply {I E:Type*} [AddCommMonoid E] [Module ℂ E] (f:I→E) (i:I) :
    fromKet f (ket i)=f i := by simp [fromKet,ket]
theorem op_ext {I E:Type*} [AddCommMonoid E] [Module ℂ E] (A B:Ket I→ₗ[ℂ]E)
    (h:∀ i,A (ket i)=B (ket i)) : A=B := by apply Finsupp.basisSingleOne.ext;exact h

def embed (I:Type*) [DecidableEq I] : Ket I→ₗ[ℂ]Hilb I := fromKet (fun i=>lp.single 2 i 1)
@[simp] theorem embed_ket {I:Type*} [DecidableEq I] (i:I) : embed I (ket i)=lp.single 2 i 1 :=
  fromKet_apply _ _

theorem single_as {I:Type*} (i:I) (c:ℂ) : Finsupp.single i c=c • ket i := by
  simp [ket,Finsupp.smul_single']

@[simp] theorem embed_coordinate {I:Type*} [DecidableEq I] (x:Ket I) (i:I) : embed I x i=x i := by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg]
  | single j c=>rw [single_as,map_smul,embed_ket];simp [ket,lp.single_apply,Pi.single_apply,Finsupp.single_apply]

theorem injective (I:Type*) [DecidableEq I] : Function.Injective (embed I) := by
  intro x y h;ext i;simpa using congrArg (fun z:Hilb I=>z i) h

def domain (I:Type*) [DecidableEq I] := LinearMap.range (embed I)
def toDomain (I:Type*) [DecidableEq I] : Ket I≃ₗ[ℂ]domain I := LinearEquiv.ofInjective _ (injective I)

theorem dense (I:Type*) [DecidableEq I] : Dense ((domain I):Set (Hilb I)) := by
  intro x
  have hsum:=lp.hasSum_single (p:=2) (by norm_num : (2:ℝ≥0∞)≠⊤) x
  apply isClosed_closure.mem_of_tendsto hsum;filter_upwards [] with s;apply subset_closure
  apply Submodule.sum_mem;intro i _
  refine ⟨(x i) • ket i,?_⟩;rw [map_smul,embed_ket,←lp.single_smul];simp

def pair {I:Type*} [DecidableEq I] (x y:Ket I) : ℂ := inner ℂ (embed I x) (embed I y)
@[simp] theorem pair_ket {I:Type*} [DecidableEq I] (i j:I) : pair (ket i) (ket j)=if i=j then 1 else 0 := by
  simp [pair,lp.inner_single_left,lp.single_apply,Pi.single_apply,eq_comm]
@[simp] theorem pair_smul_left {I:Type*} [DecidableEq I] (c:ℂ) (x y:Ket I) : pair (c • x) y=conj c*pair x y := by simp [pair,inner_smul_left]
@[simp] theorem pair_smul_right {I:Type*} [DecidableEq I] (c:ℂ) (x y:Ket I) : pair x (c • y)=c*pair x y := by simp [pair,inner_smul_right]
@[simp] theorem pair_add_left {I:Type*} [DecidableEq I] (x y z:Ket I) : pair (x+y) z=pair x z+pair y z := by simp [pair,inner_add_left]
@[simp] theorem pair_add_right {I:Type*} [DecidableEq I] (x y z:Ket I) : pair x (y+z)=pair x y+pair x z := by simp [pair,inner_add_right]
@[simp] theorem pair_zero_left {I:Type*} [DecidableEq I] (x:Ket I) : pair 0 x=0 := by simp [pair]
@[simp] theorem pair_zero_right {I:Type*} [DecidableEq I] (x:Ket I) : pair x 0=0 := by simp [pair]

def Adj {I:Type*} [DecidableEq I] (A B:Module.End ℂ (Ket I)) : Prop :=
  ∀ x y,pair (A x) y=pair x (B y)

theorem adj_basis {I:Type*} [DecidableEq I] {A B:Module.End ℂ (Ket I)}
    (h:∀ i j,pair (A (ket i)) (ket j)=pair (ket i) (B (ket j))) : Adj A B := by
  have hi (i:I) (y:Ket I) : pair (A (ket i)) y=pair (ket i) (B y) := by
    induction y using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg]
    | single j c=>rw [single_as];simp [h]
  intro x y;induction x using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg]
  | single i c=>rw [single_as];simp [hi]

end AdS4CFT3.SingletonKets
#print axioms AdS4CFT3.SingletonKets.adj_basis
