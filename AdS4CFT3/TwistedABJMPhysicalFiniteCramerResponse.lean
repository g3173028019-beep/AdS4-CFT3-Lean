import AdS4CFT3.TwistedABJMActualDeterminantWeylSourceResponse
/-! # Exact finite nonsingular linear response differentiated by Cramer's rule

For the actual finite microscopic Jacobian path, rather
than differentiating a discontinuous total inverse at a
singular point, use Cramer's polynomials divided by the
nonzero determinant on its open regular neighborhood.
Then x(t) uniquely solves M(t)x(t)=b(t), has an actual
complex derivative, and its derivative solves precisely
 M x' = b' − M' x.
No omission of derivative of the solving matrix or
assumption of an independent path for x is needed. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {I:Type*}[Fintype I][DecidableEq I]

def physicalCramerSolution(M:Matrix I I ℂ)(b:I→ℂ):I→ℂ:=fun i=>M.cramer b i/M.det

theorem physical_cramer_solution_eq_smul(M:Matrix I I ℂ)(b:I→ℂ):
    physicalCramerSolution M b=M.det⁻¹ • M.cramer b:=by
  funext i
  simp [physicalCramerSolution,div_eq_mul_inv,mul_comm]

theorem physical_cramer_solution_solves(M:Matrix I I ℂ)(b:I→ℂ)(D:M.det≠0):
    M.mulVec (physicalCramerSolution M b)=b:=by
  rw [physical_cramer_solution_eq_smul,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ D,one_smul]

theorem physical_cramer_solution_unique(M:Matrix I I ℂ)(b x:I→ℂ)(D:M.det≠0)(E:M.mulVec x=b):
    x=physicalCramerSolution M b:=by
  have Inj:Function.Injective M.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))
  exact Inj (E.trans (physical_cramer_solution_solves M b D).symm)

def physicalCramerCoordinateRate(M M':Matrix I I ℂ)(b b':I→ℂ)(i:I):ℂ:=
  (actualDeterminantRate (M.updateCol i b) (M'.updateCol i b')*M.det-
    (M.updateCol i b).det*actualDeterminantRate M M')/M.det^2

theorem physical_cramer_coordinate_path_derivative {Mt:ℂ→Matrix I I ℂ}{M M':Matrix I I ℂ}{bt:ℂ→I→ℂ}{b b':I→ℂ}
    (M0:Mt 0=M)(b0:bt 0=b)(nM:M.det≠0)
    (MD:∀i j,HasDerivAt (fun t=>Mt t i j) (M' i j) 0)
    (BD:∀i,HasDerivAt (fun t=>bt t i) (b' i) 0)(i:I):
    HasDerivAt (fun t=>physicalCramerSolution (Mt t) (bt t) i) (physicalCramerCoordinateRate M M' b b' i) 0:=by
  have D(i':I)(j:I):HasDerivAt (fun t=>(Mt t).updateCol i (bt t) i' j) (M'.updateCol i b' i' j) 0:=by
    simp only [Matrix.updateCol_apply]
    by_cases E:j=i
    · simpa only [if_pos E] using BD i'
    · simpa only [if_neg E] using MD i' j
  have U:(Mt 0).updateCol i (bt 0)=M.updateCol i b:=by rw [M0,b0]
  have E:=(actual_matrix_determinant_derivative U D).fun_div (actual_matrix_determinant_derivative M0 MD) (by rw [M0];exact nM)
  rw [M0,b0] at E
  simpa only [physicalCramerSolution,Matrix.cramer_apply,physicalCramerCoordinateRate,Pi.div_apply] using E

theorem physical_cramer_path_system_differentiated {Mt:ℂ→Matrix I I ℂ}{M M':Matrix I I ℂ}{bt:ℂ→I→ℂ}{b b':I→ℂ}
    (M0:Mt 0=M)(b0:bt 0=b)(nM:M.det≠0)
    (MD:∀i j,HasDerivAt (fun t=>Mt t i j) (M' i j) 0)
    (BD:∀i,HasDerivAt (fun t=>bt t i) (b' i) 0):
    M.mulVec (physicalCramerCoordinateRate M M' b b')=b'-M'.mulVec (physicalCramerSolution M b):=by
  let xt(t:ℂ):I→ℂ:=physicalCramerSolution (Mt t) (bt t)
  let x:=physicalCramerSolution M b
  let x':=physicalCramerCoordinateRate M M' b b'
  have X0:xt 0=x:=by simp only [xt,x,M0,b0]
  have XD(i:I):HasDerivAt (fun t=>xt t i) (x' i) 0:=physical_cramer_coordinate_path_derivative M0 b0 nM MD BD i
  have NZ:∀ᶠt:ℂ in 𝓝 0,(Mt t).det≠0:=
    (actual_matrix_determinant_derivative M0 MD).continuousAt.eventually_ne (by rw [M0];exact nM)
  funext i
  have E(j:I):HasDerivAt (fun t=>Mt t i j*xt t j) (M' i j*x j+M i j*x' j) 0:=by
    have H:=(MD i j).mul (XD j)
    rw [M0,X0] at H
    exact H
  have L:HasDerivAt (fun t=>(Mt t).mulVec (xt t) i)
      (M'.mulVec x i+M.mulVec x' i) 0:=by
    have H:=HasDerivAt.fun_sum (u:=univ) (fun j:I=>fun _=>E j)
    simpa only [Matrix.mulVec,dotProduct,Finset.sum_add_distrib] using H
  have R:HasDerivAt (fun t=>(Mt t).mulVec (xt t) i) (b' i) 0:=by
    apply (BD i).congr_of_eventuallyEq
    filter_upwards [NZ] with t nt
    exact congrFun (physical_cramer_solution_solves (Mt t) (bt t) nt) i
  change M.mulVec x' i=b' i-M'.mulVec x i
  linear_combination L.unique R

theorem physical_cramer_coordinate_rate_unique {M M':Matrix I I ℂ}{b b':I→ℂ}(nM:M.det≠0)
    (x v:I→ℂ)(X:M.mulVec x=b)(V:M.mulVec v=b'-M'.mulVec x)
    (Mt:ℂ→Matrix I I ℂ)(bt:ℂ→I→ℂ)(M0:Mt 0=M)(b0:bt 0=b)
    (MD:∀i j,HasDerivAt (fun t=>Mt t i j) (M' i j) 0)
    (BD:∀i,HasDerivAt (fun t=>bt t i) (b' i) 0):
    physicalCramerCoordinateRate M M' b b'=v:=by
  have X0:=physical_cramer_solution_unique M b x nM X
  have E:=physical_cramer_path_system_differentiated M0 b0 nM MD BD
  rw [←X0] at E
  have Inj:Function.Injective M.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nM))
  exact Inj (E.trans V.symm)

#print axioms physical_cramer_coordinate_path_derivative
#print axioms physical_cramer_path_system_differentiated
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
