import AdS4CFT3.TwistedABJMFixedCharacteristicJet
/-! # Exact characteristic-coordinate matrix: V · Dcoeff is diagonal -/
noncomputable section
open scoped Classical Polynomial Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial Matrix
variable {N:ℕ}
theorem lower_characteristic_coefficient_eval(z:CoeffPoint N)(w:ℂ):
    (characteristic (lowerTuple z)).eval w=w^N+∑m:Fin N,w^m.val*coefficientMap z (.inl m):=by
  rw [←coefficientMap_lower_characteristic z,monicCoefficientPoly,eval_add,eval_X_pow,coefficientPoly_eval]
  rfl
theorem upper_characteristic_coefficient_eval(z:CoeffPoint N)(w:ℂ):
    (characteristic (upperTuple z)).eval w=w^N+∑m:Fin N,w^m.val*coefficientMap z (.inr m):=by
  rw [←coefficientMap_upper_characteristic z,monicCoefficientPoly,eval_add,eval_X_pow,coefficientPoly_eval]
  rfl

theorem characteristic_jacobian_times_evaluation(z:CoeffPoint N):
    rootEvaluation z*coefficientJacobian z=Matrix.diagonal (fun u=> -deletedRootProduct z u):=by
  apply Matrix.ext_iff_mulVec.mpr
  intro v;rw [←mulVec_mulVec]
  have D:=chart_path_derivative coefficientMap z v
    ((coefficient_map_contDiff N).differentiable (by norm_num) z)
  change HasDerivAt (fun t=>coefficientMap (rootPath z v t)) ((coefficientJacobian z).mulVec v) 0 at D
  have Dcoord(u:CoeffIndex N):HasDerivAt (fun t=>coefficientMap (rootPath z v t) u)
      ((coefficientJacobian z).mulVec v u) 0:=(hasDerivAt_pi.mp D) u
  funext u;rw [Matrix.mulVec_diagonal]
  rcases u with i|j
  · rw [rootEvaluation_lower_action]
    have S:HasDerivAt (fun t:ℂ=>(z (.inl i))^N+
        ∑m:Fin N,(z (.inl i))^m.val*coefficientMap (rootPath z v t) (.inl m))
      (∑m:Fin N,(z (.inl i))^m.val*(coefficientJacobian z).mulVec v (.inl m)) 0:=
      (HasDerivAt.fun_sum (fun m _=>(Dcoord (.inl m)).const_mul ((z (.inl i))^m.val))).const_add _
    have E:(fun t:ℂ=>(characteristic (fun j=>z (.inl j)+t*v (.inl j))).eval (z (.inl i)))=
        (fun t:ℂ=>(z (.inl i))^N+∑m:Fin N,(z (.inl i))^m.val*coefficientMap (rootPath z v t) (.inl m)):=by
      funext t
      exact lower_characteristic_coefficient_eval (rootPath z v t) (z (.inl i))
    have C:=fixed_characteristic_jet (lowerTuple z) (lowerTuple v) i
    simp only [lowerTuple] at C
    rw [E] at C
    change _= -(∏j∈univ.erase i,(z (.inl i)-z (.inl j)))*v (.inl i)
    calc _= -(v (.inl i))*(∏j∈univ.erase i,(z (.inl i)-z (.inl j))):=S.unique C
         _=_:=by ring
  · rw [rootEvaluation_upper_action]
    have S:HasDerivAt (fun t:ℂ=>(z (.inr j))^N+
        ∑m:Fin N,(z (.inr j))^m.val*coefficientMap (rootPath z v t) (.inr m))
      (∑m:Fin N,(z (.inr j))^m.val*(coefficientJacobian z).mulVec v (.inr m)) 0:=
      (HasDerivAt.fun_sum (fun m _=>(Dcoord (.inr m)).const_mul ((z (.inr j))^m.val))).const_add _
    have E:(fun t:ℂ=>(characteristic (fun i=>z (.inr i)+t*v (.inr i))).eval (z (.inr j)))=
        (fun t:ℂ=>(z (.inr j))^N+∑m:Fin N,(z (.inr j))^m.val*coefficientMap (rootPath z v t) (.inr m)):=by
      funext t
      exact upper_characteristic_coefficient_eval (rootPath z v t) (z (.inr j))
    have C:=fixed_characteristic_jet (upperTuple z) (upperTuple v) j
    simp only [upperTuple] at C
    rw [E] at C
    change _= -(∏i∈univ.erase j,(z (.inr j)-z (.inr i)))*v (.inr j)
    calc _= -(v (.inr j))*(∏i∈univ.erase j,(z (.inr j)-z (.inr i))):=S.unique C
         _=_:=by ring

theorem exact_characteristic_jacobian_product(z:CoeffPoint N):
    (rootEvaluation z).det*(coefficientJacobian z).det=∏u:CoeffIndex N,deletedRootProduct z u:=by
  rw [←det_mul,characteristic_jacobian_times_evaluation,det_diagonal]
  simp only [Finset.prod_neg,card_univ,Fintype.card_sum,Fintype.card_fin]
  rw [←two_mul,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul]

#print axioms exact_characteristic_jacobian_product
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
