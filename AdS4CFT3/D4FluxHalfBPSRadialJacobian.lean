import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Biunitary gauge-orbit Jacobian in the half-BPS ABJM matrix reduction

At a real positive diagonal bifundamental, differentiate U Z V†:
δZ=A diag(r)-diag(r) B with antihermitian gauge generators. The two
off-diagonal complex gauge modes at i<j map by a real four-dimensional
block. Its determinant is (rⱼ²-rᵢ²)², *not* (rⱼ-rᵢ)² as for one
Hermitian adjoint. A diagonal relative phase supplies a single extra rᵢ
from each radial plane, while the simultaneous stabilizer is excluded.
The resulting determinant of the regular slice gives the local radial
density of arXiv:0904.4605 (3.6). Its zeros locate precisely the failure
of this singular-value coordinate chart; no division by a coincident
eigenvalue or claim about global gauge volumes is made. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSRadialJacobian
open Matrix Complex
abbrev Pair (N:ℕ):={p:Fin N×Fin N // p.1<p.2}
def gauge {N:ℕ} (r:Fin N→ℝ) (A B:Matrix (Fin N) (Fin N) ℂ):Matrix (Fin N) (Fin N) ℂ:=
  A*diagonal (fun i=>(r i:ℂ))-diagonal (fun i=>(r i:ℂ))*B
theorem entry {N:ℕ} (r:Fin N→ℝ) (A B:Matrix (Fin N) (Fin N) ℂ) (i j:Fin N):
    gauge r A B i j=A i j*(r j:ℂ)-(r i:ℂ)*B i j := by simp [gauge]
theorem off_diagonal {N:ℕ} (r:Fin N→ℝ) (A B:Matrix (Fin N) (Fin N) ℂ) (i j:Fin N)
    (H:A j i= -star (A i j)) (K:B j i= -star (B i j)):
    gauge r A B i j=(r j:ℂ)*A i j-(r i:ℂ)*B i j ∧
    star (gauge r A B j i)= -(r i:ℂ)*A i j+(r j:ℂ)*B i j := by
  constructor
  · rw [entry];ring
  · rw [entry,H,K];simp;ring
def block (a b:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=!![
  b,0,-a,0;
  0,b,0,-a;
  -a,0,b,0;
  0,-a,0,b]
def paired (z w:ℂ):Fin 4→ℝ:=![z.re,z.im,w.re,w.im]
theorem real_map (a b:ℝ) (z w:ℂ):block a b *ᵥ paired z w=
    paired ((b:ℂ)*z-(a:ℂ)*w) (-(a:ℂ)*z+(b:ℂ)*w) := by
  funext i;fin_cases i <;>simp [block,paired,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_succ,Complex.mul_re,Complex.mul_im] <;>ring
theorem off_jacobian (a b:ℝ):(block a b).det=(b^2-a^2)^2 := by
  have E:(2:Fin 4).succAbove (2:Fin 3)=3:=by decide
  simp [block,Matrix.det_succ_row_zero,Matrix.det_fin_three,Fin.sum_univ_succ,Matrix.cons_val_succ,E];ring
theorem singular_pair {a b:ℝ} (A:0≤a) (B:0≤b):(block a b).det=0 ↔a=b := by
  rw [off_jacobian];constructor
  · intro H;have E:b^2-a^2=0:=sq_eq_zero_iff.mp H
    exact (sq_eq_sq₀ A B).mp (sub_eq_zero.mp E).symm
  · rintro rfl;simp
def radial (r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,0;0,r]
theorem plane (r d α:ℝ):radial r *ᵥ ![d,α]=![(d+Complex.I*(r*α):ℂ).re,(d+Complex.I*(r*α):ℂ).im]:=by
  funext i;fin_cases i <;>simp [radial,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_succ,Complex.mul_re,Complex.mul_im]
theorem diagonal_jacobian (r:ℝ):(radial r).det=r:=by simp [radial,Matrix.det_fin_two]
abbrev Coordinates (N:ℕ):=(Fin 2×Fin N)⊕(Fin 4×Pair N)
def jac {N:ℕ} (r:Fin N→ℝ):Matrix (Coordinates N) (Coordinates N) ℝ:=
  fromBlocks (blockDiagonal (fun i=>radial (r i))) 0 0
    (blockDiagonal (fun p:Pair N=>block (r p.val.1) (r p.val.2)))
def density {N:ℕ} (r:Fin N→ℝ):ℝ:=(∏i,r i)*∏p:Pair N,((r p.val.2)^2-(r p.val.1)^2)^2
theorem gauge_volume {N:ℕ} (r:Fin N→ℝ):(jac r).det=density r := by
  rw [jac,Matrix.det_fromBlocks_zero₂₁,Matrix.det_blockDiagonal,Matrix.det_blockDiagonal]
  simp only [diagonal_jacobian,off_jacobian,density]
theorem regular {N:ℕ} (r:Fin N→ℝ) (P:∀i,0<r i):
    (jac r).det≠0 ↔ Function.Injective r := by
  rw [gauge_volume,density]
  have A:(∏i,r i)≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>(P i).ne'
  rw [mul_ne_zero_iff,and_iff_right A,Finset.prod_ne_zero_iff]
  constructor
  · intro F i j E
    by_contra H
    rcases lt_or_gt_of_ne H with H|H
    · have Z:=F ⟨(i,j),H⟩ (Finset.mem_univ _);simp [E] at Z
    · have Z:=F ⟨(j,i),H⟩ (Finset.mem_univ _);simp [E] at Z
  · intro F p _
    have N:r p.val.1≠r p.val.2:=fun e=>p.property.ne (F e)
    rw [←off_jacobian]
    exact fun z=>N ((singular_pair (P _).le (P _).le).mp z)
end AdS4CFT3.D4FluxHalfBPSRadialJacobian
#print axioms AdS4CFT3.D4FluxHalfBPSRadialJacobian.gauge_volume
#print axioms AdS4CFT3.D4FluxHalfBPSRadialJacobian.regular
