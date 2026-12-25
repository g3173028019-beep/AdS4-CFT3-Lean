import AdS4CFT3.TwistedABJMCharacteristicJacobian
/-! # Chain rule for the actual full cleared-row quotient
The Bethe remainder coefficients vanish at a genuine Weyl-distinct
regular solution. When the remainder is evaluated at a moving root,
the derivative of the evaluation matrix multiplies zero. Hence the
full 2N cleared-row derivative equals the root evaluation matrix,
times the smooth symmetric remainder Jacobian, times the monic
characteristic coefficient Jacobian, with the upper row's exact
common flavor factor. This is an identity in the true microscopic
equations, retaining both gauge nodes and all four flavors. -/
noncomputable section
open scoped Classical Polynomial Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial Matrix
variable {N:ℕ}

def clearedRows(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples
    (fun i=>(lowerRowPolynomial k Y (upperTuple z)).eval (lowerTuple z i))
    (fun j=>(upperRowPolynomial k τ Y (lowerTuple z)).eval (upperTuple z j))

def upperFlavorScale(N:ℕ)(Y:Flavors):CoeffPoint N:=Sum.elim (fun _=>1) (fun _=>(Y 0*Y 1)^N)

def quotientClearedJacobian(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):
    Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  Matrix.diagonal (upperFlavorScale N Y)*rootEvaluation z*
    quotientJacobian k τ Y (coefficientMap z)*coefficientJacobian z

theorem true_quotient_composite_derivative(k:ℕ)(τ:ℂ)(Y:Flavors)(z v:CoeffPoint N):
    HasDerivAt (fun t=>quotientRows k τ Y (coefficientMap (rootPath z v t)))
      ((quotientJacobian k τ Y (coefficientMap z)).mulVec ((coefficientJacobian z).mulVec v)) 0:=by
  have D:=chart_path_derivative coefficientMap z v
    ((coefficient_map_contDiff N).differentiable (by norm_num) z)
  have H:HasFDerivAt (quotientRows (N:=N) k τ Y) (fderiv ℂ (quotientRows k τ Y) (coefficientMap z)) (coefficientMap z):=
    ((quotient_rows_contDiff k τ Y).differentiable (by norm_num) (coefficientMap z)).hasFDerivAt
  change HasDerivAt (fun t=>coefficientMap (rootPath z v t)) ((coefficientJacobian z).mulVec v) 0 at D
  have E:=H.comp_hasDerivAt_of_eq (0:ℂ) D (congrArg coefficientMap (rootPath_at_zero z v).symm)
  unfold quotientJacobian
  rw [derivativeMatrix_action]
  exact E

theorem path_coordinate_deriv (z v:CoeffPoint N)(i:CoeffIndex N):
    HasDerivAt (fun t=>rootPath z v t i) (v i) 0:=(hasDerivAt_pi.mp (rootPath_deriv z v)) i

theorem evaluated_quotient_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z v:CoeffPoint N)
    (X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    HasDerivAt (fun t=>clearedRows k τ Y (rootPath z v t))
      ((quotientClearedJacobian k τ Y z).mulVec v) 0:=by
  let q(t:ℂ):CoeffPoint N:=quotientRows k τ Y (coefficientMap (rootPath z v t))
  let d:CoeffPoint N:=(quotientJacobian k τ Y (coefficientMap z)).mulVec ((coefficientJacobian z).mulVec v)
  have qD(u:CoeffIndex N):HasDerivAt (fun t=>q t u) (d u) 0:=
    (hasDerivAt_pi.mp (true_quotient_composite_derivative k τ Y z v)) u
  have qzero:q 0=0:=by
    unfold q
    rw [rootPath_at_zero,true_vacuum_zero_quotient_rows ny B z X Z R S]
  have term(u m:CoeffIndex N)(p:ℕ):
      HasDerivAt (fun t=>(rootPath z v t u)^p*q t m) ((z u)^p*d m) 0:=by
    have T:=((path_coordinate_deriv z v u).pow p).mul (qD m)
    simp only [Pi.pow_apply,rootPath_at_zero,qzero,Pi.zero_apply,mul_zero,zero_add] at T
    exact T.congr_of_eventuallyEq (.of_forall (fun _=>rfl))
  apply hasDerivAt_pi.mpr
  rintro (i|j)
  · have D:HasDerivAt (fun t=>∑m:Fin N,(rootPath z v t (.inl i))^m.val*q t (.inl m))
        (∑m:Fin N,(z (.inl i))^m.val*d (.inl m)) 0:=
      HasDerivAt.fun_sum (fun m _=>term (.inl i) (.inl m) m.val)
    have E:(fun t=>clearedRows k τ Y (rootPath z v t) (.inl i))=
        (fun t=>∑m:Fin N,(rootPath z v t (.inl i))^m.val*q t (.inl m)):=by
      funext t
      exact actual_lower_evaluation_of_quotient k τ ny B (rootPath z v t) i
    rw [E,quotientClearedJacobian,←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,Matrix.mulVec_diagonal]
    change HasDerivAt _ (1*(rootEvaluation z).mulVec d (.inl i)) 0
    rw [one_mul,rootEvaluation_lower_action]
    exact D
  · have D:HasDerivAt (fun t=>(Y 0*Y 1)^N*∑m:Fin N,(rootPath z v t (.inr j))^m.val*q t (.inr m))
        ((Y 0*Y 1)^N*∑m:Fin N,(z (.inr j))^m.val*d (.inr m)) 0:=
      (HasDerivAt.fun_sum (fun m _=>term (.inr j) (.inr m) m.val)).const_mul _
    have E:(fun t=>clearedRows k τ Y (rootPath z v t) (.inr j))=
        (fun t=>(Y 0*Y 1)^N*∑m:Fin N,(rootPath z v t (.inr j))^m.val*q t (.inr m)):=by
      funext t
      exact actual_upper_evaluation_of_quotient k τ ny (rootPath z v t) j
    rw [E,quotientClearedJacobian,←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,Matrix.mulVec_diagonal]
    change HasDerivAt _ ((Y 0*Y 1)^N*(rootEvaluation z).mulVec d (.inr j)) 0
    rw [rootEvaluation_upper_action]
    exact D

theorem exact_quotient_cleared_det(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):
    (quotientClearedJacobian k τ Y z).det=
      (Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det*
        ∏u:CoeffIndex N,deletedRootProduct z u:=by
  unfold quotientClearedJacobian
  simp only [det_mul,det_diagonal]
  have E:(∏u:CoeffIndex N,upperFlavorScale N Y u)=(Y 0*Y 1)^(N*N):=by
    rw [Fintype.prod_sum_type]
    simp [upperFlavorScale,←pow_mul]
  rw [E]
  calc
    _=(Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det*
        ((rootEvaluation z).det*(coefficientJacobian z).det):=by ring
    _=_:=by rw [exact_characteristic_jacobian_product]

#print axioms evaluated_quotient_derivative
#print axioms exact_quotient_cleared_det
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
