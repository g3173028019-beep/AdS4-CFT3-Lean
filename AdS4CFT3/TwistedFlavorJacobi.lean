import AdS4CFT3.TwistedFlavorPhysical
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! # Jacobi differentiation of a genuine finite Bethe determinant
For arbitrary complex matrix paths the differential is the adjugate trace
(including singular matrices). Proof uses polynomial differentiability,
split row directions and exact determinant multilinearity; no inverse or
choice of eigenvalues is required. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Matrix
open scoped Topology ContDiff
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def detFun (A:ι→ι→ℂ):ℂ:=(Matrix.of A).det
theorem analytic_detFun (A:ι→ι→ℂ):AnalyticAt ℂ detFun A:=by
  unfold detFun;simp only [Matrix.det_apply',Matrix.of_apply];apply ContDiffAt.analyticAt;fun_prop
private theorem det_row_differential (A E:ι→ι→ℂ)(i:ι):
    fderiv ℂ detFun A (Pi.single i (E i))=((Matrix.of A).updateRow i (E i)).det:=by
  let D:ι→ι→ℂ:=Pi.single i (E i)
  let q:=fun t:ℂ=>A+t • D
  have Q:HasDerivAt q D 0:=by
    have h:HasDerivAt (fun t:ℂ=>t • D) D 0:=by simpa using (hasDerivAt_id' (0:ℂ)).smul_const D
    exact h.const_add A
  have B:HasDerivAt (fun t=>detFun (q t)) (fderiv ℂ detFun A D) 0:=(analytic_detFun A).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 Q (by simp [q])
  have e(t:ℂ):Matrix.of (q t)=(Matrix.of A).updateRow i (A i +t • E i):=by
    ext a b;by_cases h:a=i
    · subst a;rw [Matrix.updateRow_self];simp [q,D]
    · rw [Matrix.updateRow_ne h];simp [q,D,h,Ne.symm h]
  have F:(fun t=>detFun (q t))=fun t=>(Matrix.of A).det+t*((Matrix.of A).updateRow i (E i)).det:=by
    funext t;unfold detFun;rw [e,Matrix.det_updateRow_add,Matrix.det_updateRow_smul];rw [show (Matrix.of A).updateRow i (A i)=Matrix.of A from Matrix.updateRow_eq_self _ i]
  rw [F] at B
  exact B.unique (by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (((Matrix.of A).updateRow i (E i)).det)).const_add ((Matrix.of A).det))
theorem jacobi_adjugate (A E:ι→ι→ℂ):
    fderiv ℂ detFun A E=Matrix.trace (Matrix.of E*(Matrix.of A).adjugate):=by
  have es:E=∑i,Pi.single i (E i):=by funext j;simp [Finset.sum_apply,Pi.single_apply]
  have row(i:ι):((Matrix.of A).updateRow i (E i)).det=∑j,E i j*(Matrix.of A).adjugate j i:=by
    rw [Matrix.det_eq_sum_mul_adjugate_row _ i]
    apply sum_congr rfl;intro j _
    simp only [Matrix.updateRow_self,Matrix.adjugate_apply]
    congr 2;ext m n;by_cases eq:m=i
    · subst m;rw [Matrix.updateRow_self,Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne eq]
  conv_lhs=>rw [es,map_sum]
  simp only [det_row_differential,row,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.of_apply]
theorem jacobi_path {M:ℂ→ι→ι→ℂ}{E:ι→ι→ℂ}{t:ℂ}(h:∀i j,HasDerivAt (fun s=>M s i j) (E i j) t):
    HasDerivAt (fun s=>(Matrix.of (M s)).det) (Matrix.trace (Matrix.of E*(Matrix.of (M t)).adjugate)) t:=by
  have d:HasDerivAt M E t:=hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mpr (h i)
  rw [←jacobi_adjugate];exact (analytic_detFun (M t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t d
#print axioms jacobi_path
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
