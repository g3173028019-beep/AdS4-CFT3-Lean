import AdS4CFT3.MABJMCurrentMatch
/-! Verify the imaginary prepotential Hessian on the positive real
section of the holomorphic square-root branch. This supplies the
derivatives used in the physical period matrix, rather than
postulating its diagonal coupling coefficients. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix Set
open scoped BigOperators

def rootProduct (x:Fin 4→ℝ):ℝ:=sqrt (∏ i,x i)
def imagPrepot (x:Fin 4→ℝ):ℝ:= -2*rootProduct x
def imagPrepotD (x:Fin 4→ℝ)(i:Fin 4):ℝ:= -rootProduct x/x i

theorem rootProduct_partial (x:Fin 4→ℝ)(hx:∀i,0<x i)(j:Fin 4):
    HasDerivAt (fun z=>rootProduct (Function.update x j z))
      (rootProduct x/(2*x j)) (x j):=by
  let P:=∏ i∈(Finset.univ:Finset (Fin 4)) \ {j},x i
  have peq: ∀ z, (∏ i,Function.update x j z i)=z*P:=fun z=>Finset.prod_update_of_mem (Finset.mem_univ j) x z
  have pp:0<P:=Finset.prod_pos (fun i _=>hx i)
  have e:∏ i,x i=x j*P:=by simpa using peq (x j)
  have h:=((hasDerivAt_id' (x j)).mul_const P).sqrt (mul_pos (hx j) pp).ne'
  have s:rootProduct x>0:=sqrt_pos.mpr (Finset.prod_pos (fun i _=>hx i))
  have q:rootProduct x^2=x j*P:=by unfold rootProduct;rw [sq_sqrt (Finset.prod_nonneg (fun i _=>(hx i).le)),e]
  unfold rootProduct at s
  unfold rootProduct
  simp_rw [peq]
  convert h using 1
  rw [←e]
  field_simp [(hx j).ne',s.ne']
  unfold rootProduct at q
  nlinarith

theorem imagPrepot_partial (x:Fin 4→ℝ)(hx:∀i,0<x i)(j:Fin 4):
    HasDerivAt (fun z=>imagPrepot (Function.update x j z)) (imagPrepotD x j) (x j):=by
  unfold imagPrepot imagPrepotD
  convert (rootProduct_partial x hx j).const_mul (-2) using 1
  ring

theorem imagPrepot_hessian (x:Fin 4→ℝ)(hx:∀i,0<x i)(i j:Fin 4):
    HasDerivAt (fun z=>imagPrepotD (Function.update x j z) i)
      (imagHess (rootProduct x) x i j) (x j):=by
  have d:=rootProduct_partial x hx j
  by_cases e:i=j
  · subst j
    unfold imagPrepotD imagHess
    simp only [Function.update_self,if_true]
    convert d.neg.fun_div (hasDerivAt_id' (x i)) (hx i).ne' using 1
    simp [Function.update_self]
    field_simp [(hx i).ne']
    ring
  · unfold imagPrepotD imagHess
    simp only [Function.update_of_ne e,if_neg e]
    convert d.neg.div_const (x i) using 1
    ring

#print axioms imagPrepot_partial
#print axioms imagPrepot_hessian
end AdS4CFT3.MABJM
