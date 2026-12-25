import AdS4CFT3.ThermalHairPolarAbelPencil

/-!
# Exact Jacobian of the gravitational and BF counterterm coordinates

Take shear rH, subtracted momentum r²J−2zr(C+H/2), the conformal
source C+H/2, BF finite part qv−log(r/μ)α_cut, and BF slope
α_cut=q(P/r³+3v/2), with q=r^(3/2). These five linear rows have
determinant exactly r³ on each cutoff, independent of frequency,
subtraction scale, and the on-shell constraint. This is distinct
from setting the *two incoming sources* to zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Matrix

def shearRow (Y : Five) (i j : Fin 5) (c : ℂ) := Y.updateRow i (Y i+c • Y j)

theorem shear_det (Y : Five) {i j : Fin 5} (ne : j≠i) (c : ℂ) :
    (shearRow Y i j c).det=Y.det :=by
  rw [shearRow,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,Matrix.det_updateRow_eq_zero ne,mul_zero,add_zero]

def subMatrix (w : Five) (r z l : ℂ) : Five :=
  let a:=shearRow w 2 0 (1/2)
  let b:=shearRow a 1 2 (-2*z/r)
  let c:=shearRow b 4 3 (3/2*r^3)
  shearRow c 3 4 (-l/r^3)

def cutWeights (r b : ℂ) : Cell:=pack r (r^2) 1 b (b/r^3)
def cutMatrix (w : Five) (r b z l : ℂ) : Five:= Matrix.diagonal (cutWeights r b)*subMatrix w r z l

def cut (r b z l : ℂ) (w : Cell) : Cell :=
  let m:=w 2+w 0/2
  let a:=b*(w 4/r^3+3/2*w 3)
  pack (r*w 0) (r^2*w 1-2*z*r*m) m (b*w 3-l*a) a

set_option maxHeartbeats 400000 in
theorem cut_column (Y : Five) {r : ℂ} (rn : r≠0) (b z l : ℂ) (i k : Fin 5) :
    cutMatrix Y r b z l i k=cut r b z l (fun t=>Y t k) i := by
  rw [cutMatrix,Matrix.diagonal_mul]
  fin_cases i <;> simp [cutWeights,subMatrix,shearRow,cut,pack,Matrix.updateRow,Function.update] <;> field_simp [rn] <;> ring

theorem cut_determinant (Y : Five) {r b : ℂ} (rn : r≠0) (weight : b^2=r^3) (z l : ℂ) :
    (cutMatrix Y r b z l).det=r^3*Y.det := by
  rw [cutMatrix,Matrix.det_mul,Matrix.det_diagonal]
  have u:(subMatrix Y r z l).det=Y.det:=by
    unfold subMatrix
    rw [shear_det _ (by decide : (4:Fin 5)≠3),shear_det _ (by decide : (3:Fin 5)≠4),
      shear_det _ (by decide : (2:Fin 5)≠1),shear_det _ (by decide : (0:Fin 5)≠2)]
  have p:(∏i,cutWeights r b i)=r^3:=by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change r*(r^2*(1*(b*(b/r^3))))=r^3
    calc _=b^2:=by field_simp [rn] <;> ring
         _=r^3:=weight
  rw [u,p]

#print axioms cut_column
#print axioms cut_determinant
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
