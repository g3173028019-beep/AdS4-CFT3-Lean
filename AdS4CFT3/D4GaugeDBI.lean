import AdS4CFT3.DibaryonAdSTransverse
/-! All ten components of the abelian gauge curvature on the static D4.
The cancelled background invariant field is zero. In spatial unit
Fubini–Study and global AdS time coordinates the inverse metric is
diag(-4,1,1,1,1). We compute the full determinant, including all mixed
electric–magnetic minors, before expanding the Lorentzian DBI density. -/
noncomputable section
namespace AdS4CFT3.D4GaugeDBI
abbrev E := Fin 4 → ℝ
/-- Components 01,02,03,12,13,23, with spatial indices from zero. -/
abbrev B := Fin 6 → ℝ
def e2 (e:E):ℝ:=∑ i,e i^2
def b2 (b:B):ℝ:=∑ i,b i^2
def pf (b:B):ℝ:=b 0*b 5-b 1*b 4+b 2*b 3
def eb (e:E) (b:B):E:=![e 0*b 3-e 1*b 1+e 2*b 0,
  e 0*b 4-e 1*b 2+e 3*b 0,e 0*b 5-e 2*b 2+e 3*b 1,
  e 1*b 5-e 2*b 4+e 3*b 3]
def curv (e:E) (b:B):Matrix (Fin 5) (Fin 5) ℝ:=
 !![0,e 0,e 1,e 2,e 3; -e 0,0,b 0,b 1,b 2; -e 1,-b 0,0,b 3,b 4;
   -e 2,-b 1,-b 3,0,b 5; -e 3,-b 2,-b 4,-b 5,0]
def g : Fin 5 → ℝ:=![-1/4,1,1,1,1]
def invg : Fin 5 → ℝ:=![-4,1,1,1,1]
def normalized (e:E) (b:B) (s:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
 1+s • (Matrix.diagonal invg * curv e b)
theorem covariant (e:E) (b:B) (s:ℝ):
 Matrix.diagonal g * normalized e b s= Matrix.diagonal g+s • curv e b:=by
  ext i j
  simp only [normalized,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [g,invg,Matrix.one_apply,Matrix.diagonal_apply] <;> ring
theorem antisymmetric (e:E) (b:B): (curv e b).transpose= -curv e b:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [curv,Matrix.transpose_apply]
private theorem det4 (M:Matrix (Fin 4) (Fin 4) ℝ):
 M.det = (-1:ℝ)^0*M 0 0*(M.submatrix Fin.succ (0:Fin 4).succAbove).det+(-1:ℝ)^1*M 0 1*(M.submatrix Fin.succ (1:Fin 4).succAbove).det+(-1:ℝ)^2*M 0 2*(M.submatrix Fin.succ (2:Fin 4).succAbove).det+(-1:ℝ)^3*M 0 3*(M.submatrix Fin.succ (3:Fin 4).succAbove).det:=by
  rw [Matrix.det_succ_row_zero M]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (-1:ℝ)^0*M 0 0*(M.submatrix Fin.succ (0:Fin 4).succAbove).det+((-1:ℝ)^1*M 0 1*(M.submatrix Fin.succ (1:Fin 4).succAbove).det+((-1:ℝ)^2*M 0 2*(M.submatrix Fin.succ (2:Fin 4).succAbove).det+((-1:ℝ)^3*M 0 3*(M.submatrix Fin.succ (3:Fin 4).succAbove).det)))=_
  ring
private theorem det5 (M:Matrix (Fin 5) (Fin 5) ℝ):
 M.det = (-1:ℝ)^0*M 0 0*(M.submatrix Fin.succ (0:Fin 5).succAbove).det+(-1:ℝ)^1*M 0 1*(M.submatrix Fin.succ (1:Fin 5).succAbove).det+(-1:ℝ)^2*M 0 2*(M.submatrix Fin.succ (2:Fin 5).succAbove).det+(-1:ℝ)^3*M 0 3*(M.submatrix Fin.succ (3:Fin 5).succAbove).det+(-1:ℝ)^4*M 0 4*(M.submatrix Fin.succ (4:Fin 5).succAbove).det:=by
  rw [Matrix.det_succ_row_zero M]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (-1:ℝ)^0*M 0 0*(M.submatrix Fin.succ (0:Fin 5).succAbove).det+((-1:ℝ)^1*M 0 1*(M.submatrix Fin.succ (1:Fin 5).succAbove).det+((-1:ℝ)^2*M 0 2*(M.submatrix Fin.succ (2:Fin 5).succAbove).det+((-1:ℝ)^3*M 0 3*(M.submatrix Fin.succ (3:Fin 5).succAbove).det+((-1:ℝ)^4*M 0 4*(M.submatrix Fin.succ (4:Fin 5).succAbove).det))))=_
  ring
def invariant (e:E) (b:B) (u:ℝ):ℝ:=1+u*(b2 b-4*e2 e)+u^2*((pf b)^2-4*e2 (eb e b))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
theorem determinant (e:E) (b:B) (s:ℝ): (normalized e b s).det=invariant e b (s^2):=by
  rw [det5]
  simp only [det4,Matrix.det_fin_three,Matrix.submatrix_apply,normalized,
    Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul,Matrix.one_apply]
  simp only [invariant,e2,b2,pf,eb,Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  norm_num [invg,curv,Fin.succAbove,Fin.succ,Fin.castSucc,Matrix.cons_val,
    Matrix.vecHead,Matrix.vecTail,Matrix.of_apply] <;> ring
def lag (e:E) (b:B):ℝ:=2*e2 e-b2 b/2
set_option backward.isDefEq.respectTransparency.types false in
theorem maxwell (e:E) (b:B):HasDerivAt (fun u:ℝ=> -Real.sqrt (invariant e b u)) (lag e b) 0:=by
  let c:=b2 b-4*e2 e
  let w:=(pf b)^2-4*e2 (eb e b)
  have h:HasDerivAt (invariant e b) c 0:=by
    convert (((hasDerivAt_id (0:ℝ)).mul_const c).const_add 1).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const w) using 1
    · rfl
    · simp
  convert (h.sqrt (by simp [invariant])).neg using 1
  simp [invariant,lag,c];ring
end AdS4CFT3.D4GaugeDBI
#print axioms AdS4CFT3.D4GaugeDBI.determinant
#print axioms AdS4CFT3.D4GaugeDBI.maxwell
