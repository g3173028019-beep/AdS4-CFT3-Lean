import AdS4CFT3.TwistedABJMCharacteristicJacobianCore
/-! # Fixed-root first jet of a factored characteristic polynomial -/
noncomputable section
open scoped Classical Polynomial Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial Matrix
variable {N:ℕ}

theorem fixed_characteristic_jet (x v:Fin N→ℂ)(i:Fin N):
    HasDerivAt (fun t:ℂ=>(characteristic (fun j=>x j+t*v j)).eval (x i))
      (-(v i)*(∏j∈univ.erase i,(x i-x j))) 0:=by
  let P(t:ℂ):ℂ:=∏j∈univ.erase i,(x i-(x j+t*v j))
  have Pdiff:DifferentiableAt ℂ P 0:=by
    unfold P
    apply DifferentiableAt.fun_finsetProd
    intro j _
    fun_prop
  have A:HasDerivAt (fun t:ℂ=>-t*v i) (-v i) 0:=by
    simpa only [one_mul,neg_mul,mul_neg] using ((hasDerivAt_id' (0:ℂ)).mul_const (-v i))
  have D:=A.mul Pdiff.hasDerivAt
  have P0:P 0=∏j∈univ.erase i,(x i-x j):=by simp [P]
  have E:(fun t:ℂ=>(characteristic (fun j=>x j+t*v j)).eval (x i))=(fun t:ℂ=>(-t*v i)*P t):=by
    funext t
    rw [characteristic_eval,←mul_prod_erase univ (fun j=>x i-(x j+t*v j)) (mem_univ i)]
    change (x i-(x i+t*v i))*P t=(-t*v i)*P t
    ring
  rw [E]
  have H:HasDerivAt ((fun t:ℂ=>-t*v i)*P) (-v i*(∏j∈univ.erase i,(x i-x j))) 0:=by
    simpa only [neg_zero,zero_mul,zero_add,add_zero,P0] using D
  exact H.congr_of_eventuallyEq (.of_forall (fun t=>rfl))

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
