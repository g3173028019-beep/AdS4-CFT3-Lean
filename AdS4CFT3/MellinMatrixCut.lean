import AdS4CFT3.MellinMixedPhysical
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Mixed one-loop cut for noncommuting perturbations
Polarizing the second derivative of the actual matrix exponential produces
AB+BA, not two simultaneously assigned eigenvalues. Projection into the
two generalized-free channels is then just the polarized Gram identity. -/
namespace AdS4CFT3.MellinMatrixCut
open Real MellinMixedPair
open scoped Matrix.Norms.Operator
noncomputable section
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℝ
def ray (A:Mat)(g:ℝ):Mat:=NormedSpace.exp (g • A)
theorem second (A:Mat):iteratedDeriv 2 (ray A) 0=A*A:=by
  have e:deriv (ray A)=fun g=>ray A g*A:=funext (fun g=>(hasDerivAt_exp_smul_const A g).deriv)
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  have d:HasDerivAt (fun g=>ray A g*A) ((ray A 0*A)*A) (0:ℝ):=(hasDerivAt_exp_smul_const A 0).mul_const A
  calc
    _=deriv (fun g=>ray A g*A) 0:=congrArg (fun f:ℝ→Mat=>deriv f 0) e
    _=(ray A 0*A)*A:=d.deriv
    _=A*A:=by simp [ray]
def jet (A:Mat)(L:ℝ):Mat:=(1/2:ℝ) • iteratedDeriv 2 (ray ((L/2) • A)) 0
theorem anticommutator (A B:Mat)(L:ℝ):
    jet (A+B) L-jet A L-jet B L=(L^2/8) • (A*B+B*A):=by
  simp only [jet,second,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [show (1/2:ℝ)*(L/2*(L/2))=L^2/8 by ring]
  simp only [add_mul,mul_add,smul_add];abel
def sym (A:Mat):Prop:=∀i j,A i j=A j i
theorem metric (A B:Mat)(hA:sym A)(hB:sym B)(x:Vec)(L:ℝ):
    dot x ((jet (A+B) L-jet A L-jet B L).mulVec x)=L^2/4*dot (A.mulVec x) (B.mulVec x):=by
  rw [anticommutator];simp only [dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hA 1 0,hB 1 0];ring
theorem polar (x y u v:Vec)(perp:dot x y=0)(hx:dot x x≠0)(hy:dot y y≠0):
    dot u v=dot x u*dot x v/dot x x+dot y u*dot y v/dot y y:=by
  have h:=gram x y (fun i=>u i+v i) perp hx hy
  have hu:=gram x y u perp hx hy;have hv:=gram x y v perp hx hy
  simp only [dot,Fin.sum_univ_two] at h hu hv ⊢
  linear_combination (h-hu-hv)/2
#print axioms metric
#print axioms polar
end
end AdS4CFT3.MellinMatrixCut
