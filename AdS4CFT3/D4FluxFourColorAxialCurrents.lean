import AdS4CFT3.ABJM
import Mathlib.Tactic

/-! # Full four-tile microscopic currents of the U(2)×U(2) axial ansatz

Use the diagonal gauge fields of arXiv:1007.4560 (3.33) and keep
independent diagonal and off-diagonal anti-bifundamental scalar
amplitudes (3.34). Columns are left colors; rows are right colors.
No two terms of a fixed flavor in a row or column can interfere.
Starting from the actual matrix products, we obtain both Gauss
currents, the temporal Noether trace, and the mixed stress tensor.
The axial ansatz is not claimed to exhaust the full index. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorAxialCurrents
open Complex Matrix
abbrev C:=Fin 2
abbrev Tile (R:Type):=C→C→R
abbrev M:=ABJM.ColorMatrix 2
def phi (A:Tile ℂ) (a:C):M:=
  if a=0 then !![A 0 0,0;0,A 1 1] else !![0,A 1 0;A 0 1,0]
def shifted (v:Tile ℝ) (A:Tile ℂ):Tile ℂ:=fun i j=> -I*(v i j:ℂ)*A i j
def density (v:Tile ℝ) (A:Tile ℂ) (i j:C):ℝ:=2*v i j*normSq (A i j)
def leftCurrent (v:Tile ℝ) (A:Tile ℂ):M:=I•∑a:C,
    (star (phi A a)*phi (shifted v A) a-star (phi (shifted v A) a)*phi A a)
def rightCurrent (v:Tile ℝ) (A:Tile ℂ):M:=I•∑a:C,
    (phi (shifted v A) a*star (phi A a)-phi A a*star (phi (shifted v A) a))
def kinetic (u v:Tile ℝ) (A:Tile ℂ):ℝ:=
  2*(∑a:C,(star (phi (shifted u A) a)*phi (shifted v A) a).trace).re
theorem align (v:Tile ℝ) (A:Tile ℂ) (a i j:C):
    phi (shifted v A) a j i= -I*(v i j:ℂ)*phi A a j i := by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>simp [phi,shifted]
private theorem bilinear (x:ℂ) (s:ℝ):
    I*(star x*(-I*(s:ℂ)*x)-star (-I*(s:ℂ)*x)*x)=(2*s*normSq x:ℝ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul,←Complex.mul_conj]
  simp [Complex.star_def];ring_nf;simp
theorem left (v:Tile ℝ) (A:Tile ℂ):leftCurrent v A=diagonal (fun i=>(∑j:C,density v A i j:ℝ):C→ℂ) := by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [leftCurrent,phi,shifted,density,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.diagonal,Complex.star_def,←Complex.mul_conj] <;>
    ring_nf <;>try simp <;>try ring
theorem right (v:Tile ℝ) (A:Tile ℂ):rightCurrent v A=diagonal (fun j=>(∑i:C,density v A i j:ℝ):C→ℂ) := by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [rightCurrent,phi,shifted,density,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.diagonal,Complex.star_def,←Complex.mul_conj] <;>
    ring_nf <;>try simp <;>try ring
theorem total_charge (v:Tile ℝ) (A:Tile ℂ):
    (leftCurrent v A).trace=(rightCurrent v A).trace := by
  rw [left,right];simp [Matrix.trace,Fin.sum_univ_two];ring
theorem stress (u v:Tile ℝ) (A:Tile ℂ):
    kinetic u v A=∑i:C,∑j:C,u i j*density v A i j := by
  simp [kinetic,phi,shifted,density,Matrix.trace,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
    Matrix.diag_apply,Fin.sum_univ_two,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring
end AdS4CFT3.D4FluxFourColorAxialCurrents
#print axioms AdS4CFT3.D4FluxFourColorAxialCurrents.left
#print axioms AdS4CFT3.D4FluxFourColorAxialCurrents.stress
