import AdS4CFT3.FlavorCartans
/-! An explicit real supercharge basis adapted to the three unit R-planes.
At k>2 all 24 physical Killing supercharges appear; independence follows
from an exact Frobenius Gram computation, not a dimension prediction. -/
noncomputable section
namespace AdS4CFT3.SuperchargeBasis
open BPSSquares FlavorCartans KillingSuperalgebra GravitinoClifford
open Orthosymplectic InternalKillingBracket Matrix

-- J sign, R sign, quarter-turn of the given two-frame.
abbrev Single := Bool×Bool×Bool
abbrev Idx := A×Single
def rotZ (r : Bool) : Matrix (Fin 2) (Fin 2) ℤ := if r then planeZ else 1
def localZ (t : Single) : Matrix Fiber (Fin 2) ℤ := chargeZ t.1 t.2.1*rotZ t.2.2
private theorem normZ : ∀ i j:Single,(localZ i*(localZ j).transpose).trace=if i=j then (2:ℤ) else 0 := by decide
private theorem turnsZ : ∀ r, rotZ r*(rotZ r).transpose=1 ∧ (rotZ r).transpose*planeZ*rotZ r=planeZ := by decide

private theorem cast_mul {I J K : Type*} [Fintype J] (X : Matrix I J ℤ) (Y : Matrix J K ℤ) :
    asR (X*Y)=asR X*asR Y := by ext i j;simp [asR,Matrix.mul_apply]
private theorem cast_trans {I J : Type*} (X : Matrix I J ℤ) : asR X.transpose=(asR X).transpose := rfl
private theorem cast_one {I:Type*} [DecidableEq I] : asR (1:Matrix I I ℤ)=1 := by
  ext i j;simp [asR,Matrix.one_apply]
private theorem cast_trace {I:Type*} [Fintype I] (Z:Matrix I I ℤ) : (Z.trace:ℝ)=(asR Z).trace := by
  simp [Matrix.trace,Matrix.diag,asR]
def turn {ι:Type*} (F : Frame ι) (r : Bool) : Frame ι := asR (rotZ r)*F
theorem turn_orthogonal {ι:Type*} [Fintype ι] (F:Frame ι) (h:F*F.transpose=1) (r:Bool) :
    turn F r*(turn F r).transpose=1 := by
  have hr:=congrArg asR (turnsZ r).1;rw [cast_mul,cast_trans,cast_one] at hr
  simp only [turn,Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc F,h,Matrix.one_mul];exact hr

theorem turn_plane {ι:Type*} [Fintype ι] [DecidableEq ι] (F:Frame ι) (r:Bool) : R (turn F r)=R F := by
  have hr:=congrArg asR (turnsZ r).2;simp only [cast_mul,cast_trans] at hr
  have e :(asR (rotZ r)).transpose*plane*asR (rotZ r)=plane:=hr
  change (((turn F r).transpose*plane*turn F r),0)=(F.transpose*plane*F,0)
  have h := congrArg (fun T=> (F.transpose*T*F,(0:RMat))) e
  simpa only [turn,Matrix.transpose_mul,Matrix.mul_assoc] using h

def member (k : ℕ) (i : Idx) : Odd (Label k 0) := asR (localZ i.2)*basis k i.1

theorem realization (k : ℕ) (a:A) (b s r:Bool) :
    member k (a,b,s,r)=BPSSquares.charge (turn (basis k a) r) b s := by
  simp only [member,localZ,cast_mul,BPSSquares.charge,prototype,turn,Matrix.mul_assoc]

def pairing {ι:Type*} [Fintype ι] (V:Odd ι) : Odd ι →ₗ[ℝ] ℝ where
  toFun U := (U*V.transpose).trace
  map_add' _ _ := by simp [Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.smul_mul]

theorem gram (k : ℕ) (i j : Idx) : pairing (member k j) (member k i)=if i=j then 2 else 0 := by
  rcases i with ⟨a,t⟩;rcases j with ⟨b,u⟩
  change ((asR (localZ t)*basis k a)*(asR (localZ u)*basis k b).transpose).trace=_
  rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (basis k a)]
  by_cases hab:a=b
  · subst b;rw [orthonormal,Matrix.one_mul,←cast_trans,←cast_mul,←cast_trace,normZ]
    split_ifs <;> simp_all
  · rw [orthogonal k a b hab,Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero]
    simp [hab]

theorem independent (k:ℕ) : LinearIndependent ℝ (member k) := by
  rw [linearIndependent_iff'];intro T g hg i hi
  have e:=congrArg (pairing (member k i)) hg
  simp only [map_sum,map_smul,map_zero,gram,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,hi,if_true] at e
  linarith

/-- Not just independent charge candidates: for N=6 this is a basis of
the entire real odd space (dimension 24). -/
theorem complete (k : ℕ) (hk : 2<k) : Submodule.span ℝ (Set.range (member k))=⊤ := by
  letI:NeZero k:=⟨by omega⟩
  apply (independent k).span_eq_top_of_card_eq_finrank
  change Fintype.card Idx=Module.finrank ℝ (Matrix Fiber (Fin (N k 0)) ℝ)
  rw [Module.finrank_matrix,N_standard,if_neg (not_le.mpr hk)]
  norm_num [Idx,Single,A,Fiber]

end AdS4CFT3.SuperchargeBasis
#print axioms AdS4CFT3.SuperchargeBasis.complete
