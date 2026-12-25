import AdS4CFT3.KillingSuperalgebra
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The AdS piece of the odd-odd bracket is a geometric Killing current:
its metric pairing with every tangent vector is the symmetrized Majorana
spinor bilinear with the actual extrinsic Lorentzian Clifford action.
The vector field is obtained from the spin-matrix commutator and is proved
infinitesimally isometric for the very ambient metric defining AdS. -/
noncomputable section
namespace AdS4CFT3.AdSKillingCurrent
open Geometry GravitinoClifford AdSSpinConnection AdSSymplectic Orthosymplectic Matrix
abbrev S4 := Fiber → ℝ

def symbol (A : RMat) (x : Ambient) (i : Fin 5) : ℝ :=
  (sign5 i:ℝ) * (((A*slash x-slash x*A)*realMat (G i)).trace/4)

def generator (A : RMat) : Ambient →ₗ[ℝ] Ambient where
  toFun := symbol A
  map_add' x y := by
    funext i;simp only [symbol,slash_add,mul_add,add_mul,Pi.add_apply,
      show ∀ X Y Z W : RMat, X+Y-(Z+W)=(X-Z)+(Y-W) from fun _ _ _ _ => by abel,
      Matrix.trace_add];ring
  map_smul' r x := by
    funext i;simp only [symbol,slash_smul,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,Matrix.trace_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

private theorem B_sum (x y : Ambient) : B x y=∑ i,(sign5 i:ℝ)*x i*y i := by
  simp [B,sign5,Fin.sum_univ_succ];ring

theorem generator_metric (A : RMat) (n x : Ambient) :
    B (generator A n) x=((A*slash n-slash n*A)*slash x).trace/4 := by
  rw [B_sum];conv_rhs => rw [show slash x=∑ i,x i • realMat (G i) from rfl,Finset.mul_sum,Matrix.trace_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  change (sign5 i:ℝ)*((sign5 i:ℝ)*_)*x i=_
  rw [Matrix.mul_smul,Matrix.trace_smul];by_cases h:i<2 <;> simp [sign5,h,smul_eq_mul] <;> ring

private theorem trace_commutator (A B C : RMat) : ((A*B-B*A)*C).trace=(A*(B*C-C*B)).trace := by
  have h : (B*A*C).trace=(A*(C*B)).trace := by rw [Matrix.mul_assoc,Matrix.trace_mul_comm B (A*C),Matrix.mul_assoc]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.mul_assoc,h]

/-- The ambient linear field is skew for the indefinite metric; in
particular its restriction is tangent and satisfies the Killing equation. -/
theorem infinitesimal_isometry (A : RMat) (n x : Ambient) :
    B (generator A n) x + B n (generator A x)=0 := by
  rw [B_symmetric n _,generator_metric,generator_metric,trace_commutator,trace_commutator,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub];ring

theorem tangent_field (A : RMat) (n : Ambient) : B n (generator A n)=0 := by
  have h:=infinitesimal_isometry A n n;rw [B_symmetric (generator A n) n] at h;linarith

def pairMatrix (u v : S4) : RMat := -(vecMulVec u v+vecMulVec v u)*Ω
def diracPair (u v : S4) (n x : Ambient) := (u ⬝ᵥ ((Ω*effective n x) *ᵥ v) +
    v ⬝ᵥ ((Ω*effective n x) *ᵥ u))/2

private theorem trace_outer (u v : S4) (M : RMat) : (vecMulVec u v*M).trace= v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_comm,←Matrix.dotProduct_mulVec]

/-- Trace/Fierz identification, normalized with Tr(ΓₐΓᵦ)=4ηₐᵦ.
The reference frame is not used; n and x are any orthogonal ambient vectors. -/
theorem actual_Dirac_current (u v : S4) (n x : Ambient) (ht : B n x=0) :
    B (generator (pairMatrix u v) n) x=diracPair u v n x := by
  have h : slash n*slash x-slash x*slash n= -(2:ℝ) • effective n x := by
    rw [effective_flux n x ht,normal_anti n x ht,neg_smul,two_smul];abel
  rw [generator_metric,trace_commutator,h]
  unfold pairMatrix diracPair
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.neg_mul,Matrix.trace_neg,
    Matrix.mul_assoc,Matrix.add_mul,Matrix.trace_add,trace_outer];ring

theorem external_simple_bracket {ι : Type*} [Fintype ι] (u v : S4) (a b : ι → ℝ) :
    ad (vecMulVec u a) (vecMulVec v b)=(a ⬝ᵥ b) • pairMatrix u v := by
  unfold ad pairMatrix;rw [Matrix.transpose_vecMulVec,Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,dotProduct_comm b a]
  have e (p q : S4) (r : ℝ) : vecMulVec p (r • q)=r • vecMulVec p q := by
    ext i j;simp [Matrix.vecMulVec_apply,smul_eq_mul];ring
  rw [e,e,←smul_add,←smul_neg,Matrix.smul_mul]

theorem generator_smul (a : ℝ) (A : RMat) (x : Ambient) : generator (a • A) x=a • generator A x := by
  funext i;change symbol (a • A) x i=a*symbol A x i
  simp only [symbol,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,Matrix.trace_smul,smul_eq_mul];ring

/-- The actual external block of the superbracket of two simple Killing
spinors gives the Dirac current times their internal positive inner product. -/
theorem simple_geometric_current {ι : Type*} [Fintype ι] (u v : S4) (a b : ι → ℝ)
    (n x : Ambient) (ht : B n x=0) :
    B (generator (ad (vecMulVec u a) (vecMulVec v b)) n) x=(a ⬝ᵥ b)*diracPair u v n x := by
  rw [external_simple_bracket,generator_smul,AdSSpinTransport.Bscale,actual_Dirac_current u v n x ht]


def column {ι : Type*} (Q : Odd ι) (a : ι) : S4 := fun i => Q i a

theorem ad_by_columns {ι : Type*} [Fintype ι] (Q P : Odd ι) :
    ad Q P=∑ a, pairMatrix (column Q a) (column P a) := by
  have hp (A B : Odd ι) : A*B.transpose=∑ a,vecMulVec (column A a) (column B a) := by
    ext i j;simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,column]
  simp only [ad,hp,pairMatrix,←Finset.sum_add_distrib,←Finset.sum_neg_distrib,Finset.sum_mul]

/-- External Dirac current for arbitrary global Killing fields, including
non-factorized finite sums. The internal basis is an actual orthonormal
basis for the real Majorana pairing. -/
theorem all_geometric_current {ι : Type*} [Fintype ι] (Q P : Odd ι)
    (n x : Ambient) (ht : B n x=0) :
    B (generator (ad Q P) n) x=∑ a, diracPair (column Q a) (column P a) n x := by
  simp_rw [←actual_Dirac_current _ _ n x ht]
  rw [ad_by_columns,generator_metric]
  simp_rw [generator_metric]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,Matrix.trace_sum,Finset.sum_div]

end AdS4CFT3.AdSKillingCurrent
#print axioms AdS4CFT3.AdSKillingCurrent.all_geometric_current
