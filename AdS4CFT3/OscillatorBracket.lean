import AdS4CFT3.OscillatorAction
/-! Multilinearity turns the elementary matrix computation into the
full arbitrary-state, arbitrary-generator osp odd anticommutator. -/
noncomputable section
namespace AdS4CFT3.OscillatorBracket
open Orthosymplectic OscillatorAction GravitinoClifford Matrix Module
variable {ι T:Type*} [Fintype ι] [DecidableEq ι] [Ring T] [Algebra ℂ T]
def blocks (Q P:Odd ι) : Internal ι×RMat := (ri Q P,ad Q P)
theorem blocks_sym (Q P:Odd ι) : blocks Q P=blocks P Q := by simp [blocks,ri,ad,add_comm]
theorem blocks_add (Q R P:Odd ι) : blocks (Q+R) P=blocks Q P+blocks R P := by
  apply Prod.ext
  · change ri (Q+R) P=ri Q P+ri R P
    simp only [ri,Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add];abel
  · change ad (Q+R) P=ad Q P+ad R P
    simp only [ad,Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul];abel
theorem blocks_scale (c:ℝ) (Q P:Odd ι) : blocks (c • Q) P=c • blocks Q P := by
  apply Prod.ext
  · change ri (c • Q) P=c • ri Q P
    simp only [ri,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_neg,smul_add]
  · change ad (c • Q) P=c • ad Q P
    simp only [ad,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_neg,smul_add,Matrix.add_mul,Matrix.neg_mul]
private theorem blocks_add_r (Q P R:Odd ι) : blocks Q (P+R)=blocks Q P+blocks Q R := by
  rw [blocks_sym,blocks_add,blocks_sym P Q,blocks_sym R Q]
private theorem blocks_scale_r (c:ℝ) (Q P:Odd ι) : blocks Q (c • P)=c • blocks Q P := by
  rw [blocks_sym,blocks_scale,blocks_sym P Q]

def lhs (D:Data ι T) : Odd ι→ₗ[ℝ]Odd ι→ₗ[ℝ]T :=
  LinearMap.mk₂ ℝ (fun Q P=>even D (blocks Q P))
    (fun Q R P=>by rw [blocks_add,map_add]) (fun c Q P=>by rw [blocks_scale,map_smul])
    (fun Q P R=>by rw [blocks_add_r,map_add]) (fun c Q P=>by rw [blocks_scale_r,map_smul])

def rhs (D:Data ι T) : Odd ι→ₗ[ℝ]Odd ι→ₗ[ℝ]T :=
  LinearMap.mk₂ ℝ (fun Q P=>odd D Q*odd D P+odd D P*odd D Q)
    (fun Q R P=>by rw [map_add,add_mul,mul_add];abel)
    (fun c Q P=>by rw [map_smul,←Complex.coe_smul c _,←Complex.coe_smul c _,smul_mul_assoc,mul_smul_comm,smul_add])
    (fun Q P R=>by rw [map_add,add_mul,mul_add];abel)
    (fun c Q P=>by rw [map_smul,←Complex.coe_smul c _,←Complex.coe_smul c _,smul_mul_assoc,mul_smul_comm,smul_add])

theorem anticommutator (D:Data ι T) (Q P:Odd ι) :
    even D (ri Q P,ad Q P)=odd D Q*odd D P+odd D P*odd D Q := by
  have he:lhs D=rhs D:=by
    apply (Matrix.stdBasis ℝ Fiber ι).ext;rintro ⟨i,a⟩
    apply (Matrix.stdBasis ℝ Fiber ι).ext;rintro ⟨j,b⟩
    simp only [Matrix.stdBasis_eq_single];exact unit_anticommutator D i j a b
  exact LinearMap.congr_fun (LinearMap.congr_fun he Q) P

theorem square (D:Data ι T) (Q:Odd ι) : even D (ri Q Q,ad Q Q)=(2:ℝ) • (odd D Q*odd D Q) := by
  rw [anticommutator,two_smul]

end AdS4CFT3.OscillatorBracket
#print axioms AdS4CFT3.OscillatorBracket.anticommutator
