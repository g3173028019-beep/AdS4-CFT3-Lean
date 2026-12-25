import AdS4CFT3.SingletonKets
import Mathlib.LinearAlgebra.TensorProduct.Basis
/-! Algebraic tensoring on the dense normalized occupation basis, with
the genuine product ℓ² pairing. This supports a graded coproduct without
assuming completed unbounded tensor-product operators. -/
noncomputable section
namespace AdS4CFT3.KetTensor
open SingletonKets Module TensorProduct
open scoped TensorProduct ComplexConjugate
variable {I J:Type*}
def bridge (I J:Type*) : (Ket I⊗[ℂ]Ket J)≃ₗ[ℂ]Ket (I×J) :=
  (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
def pure (x:Ket I) (y:Ket J) : Ket (I×J) := bridge I J (x⊗ₜ[ℂ]y)
@[simp] theorem pure_ket (i:I) (j:J) : pure (ket i) (ket j)=ket (i,j) := by
  classical
  let B:= (Finsupp.basisSingleOne (R:=ℂ) (ι:=I)).tensorProduct (Finsupp.basisSingleOne (R:=ℂ) (ι:=J))
  change B.repr (ket i⊗ₜ[ℂ]ket j)=Finsupp.single (i,j) 1
  rw [show ket i⊗ₜ[ℂ]ket j=B (i,j) by simp [B,ket],B.repr_self]
@[simp] theorem pure_smul_l (c:ℂ) (x:Ket I) (y:Ket J) : pure (c • x) y=c • pure x y := by unfold pure;rw [←smul_tmul',map_smul]
@[simp] theorem pure_smul_r (c:ℂ) (x:Ket I) (y:Ket J) : pure x (c • y)=c • pure x y := by simp [pure,tmul_smul]
@[simp] theorem pure_add_l (x y:Ket I) (z:Ket J) : pure (x+y) z=pure x z+pure y z := by simp [pure,add_tmul]
@[simp] theorem pure_add_r (x:Ket I) (y z:Ket J) : pure x (y+z)=pure x y+pure x z := by simp [pure,tmul_add]
@[simp] theorem pure_zero_l (x:Ket J) : pure (0:Ket I) x=0 := by simp [pure]
@[simp] theorem pure_zero_r (x:Ket I) : pure x (0:Ket J)=0 := by simp [pure]

theorem coordinate (x:Ket I) (y:Ket J) (i:I) (j:J) : pure x y (i,j)=x i*y j := by
  classical
  have e (k:I) (y:Ket J) : pure (ket k) y (i,j)=ket k i*y j := by
    induction y using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg,mul_add]
    | single l c=>rw [single_as l c,pure_smul_r,pure_ket];simp [ket, Finsupp.single_apply,Prod.ext_iff,mul_ite,ite_mul] <;> aesop
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg,add_mul]
  | single k c=>rw [single_as];simp [e,mul_assoc]

def both (A:Module.End ℂ (Ket I)) (B:Module.End ℂ (Ket J)) : Module.End ℂ (Ket (I×J)) :=
  (bridge I J).conj (TensorProduct.map A B)

@[simp] theorem both_pure (A:Module.End ℂ (Ket I)) (B:Module.End ℂ (Ket J)) (x:Ket I) (y:Ket J) :
    both A B (pure x y)=pure (A x) (B y) := by simp [both,pure,LinearEquiv.conj_apply_apply]

theorem ext_pure {A B:Module.End ℂ (Ket (I×J))} (h:∀ x y,A (pure x y)=B (pure x y)) : A=B := by
  apply op_ext;rintro ⟨i,j⟩;rw [←pure_ket];exact h _ _

theorem both_mul (A C:Module.End ℂ (Ket I)) (B D:Module.End ℂ (Ket J)) :
    both A B*both C D=both (A*C) (B*D) := by
  apply ext_pure;intro x y;change both A B (both C D (pure x y))=_;simp [Module.End.mul_apply]
@[simp] theorem both_one : both (1:Module.End ℂ (Ket I)) (1:Module.End ℂ (Ket J))=1 := by
  apply ext_pure;intro x y;simp
@[simp] theorem add_l (A C:Module.End ℂ (Ket I)) (B:Module.End ℂ (Ket J)) :
    both (A+C) B=both A B+both C B := by apply ext_pure;intro x y;simp
@[simp] theorem add_r (A:Module.End ℂ (Ket I)) (B C:Module.End ℂ (Ket J)) :
    both A (B+C)=both A B+both A C := by apply ext_pure;intro x y;simp
@[simp] theorem smul_l (c:ℂ) (A:Module.End ℂ (Ket I)) (B:Module.End ℂ (Ket J)) :
    both (c • A) B=c • both A B := by apply ext_pure;intro x y;simp
@[simp] theorem smul_r (c:ℂ) (A:Module.End ℂ (Ket I)) (B:Module.End ℂ (Ket J)) :
    both A (c • B)=c • both A B := by apply ext_pure;intro x y;simp

private theorem ket_left {K:Type*} [DecidableEq K] (i:K) (x:Ket K) : pair (ket i) x=x i := by
  simp [pair,lp.inner_single_left]
private theorem ket_right {K:Type*} [DecidableEq K] (i:K) (x:Ket K) : pair x (ket i)=conj (x i) := by
  simp [pair,lp.inner_single_right]

theorem adj [DecidableEq I] [DecidableEq J] {A C:Module.End ℂ (Ket I)} {B D:Module.End ℂ (Ket J)}
    (ha:Adj A C) (hb:Adj B D) : Adj (both A B) (both C D) := by
  apply adj_basis;rintro ⟨i,j⟩ ⟨k,l⟩
  rw [ket_right,ket_left,←pure_ket i j,←pure_ket k l,both_pure,both_pure,coordinate,coordinate,map_mul]
  have h₁:=ha (ket i) (ket k);rw [ket_left,ket_right] at h₁
  have h₂:=hb (ket j) (ket l);rw [ket_left,ket_right] at h₂
  rw [h₁,h₂]

end AdS4CFT3.KetTensor
#print axioms AdS4CFT3.KetTensor.adj
