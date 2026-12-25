import AdS4CFT3.TwistedABJMActualJacobianSourceResponse
/-! # Exact physical gauge response: determinant and vector Weyl measure

Differentiate the unsquared actual ordinary Jacobian by its
finite Leibniz formula, with one differentiated entry in
each term. The vector Weyl factor must be differentiated too:
its ordered off-diagonal pair (i,j) contributes
−(x_j/x_i)/(1−x_j/x_i)·(w_j−w_i).
This includes both orientations in each node and leaves the
diagonal factor 1 fixed. On an actual active branch, all
original denominators and the true determinant are nonzero,
so the logarithmic physical gauge response is exactly
  d det J / det J − χ_lower − χ_upper.
This is a true finite derivative, not an approximation by
the continuum gauge entropy or by the squared handle. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def actualDeterminantRate {J:Type*}[Fintype J][DecidableEq J]
    (M B:Matrix J J ℂ):ℂ:=
  ∑σ:Equiv.Perm J,((Equiv.Perm.sign σ:ℤ):ℂ)*
    ∑i:J,B (σ i) i*∏j∈univ.erase i,M (σ j) j

theorem actual_matrix_determinant_derivative {J:Type*}[Fintype J][DecidableEq J]
    {Mt:ℂ→Matrix J J ℂ}{M B:Matrix J J ℂ}
    (M0:Mt 0=M)(D:∀i j: J,HasDerivAt (fun t=>Mt t i j) (B i j) 0):
    HasDerivAt (fun t=>(Mt t).det) (actualDeterminantRate M B) 0:=by
  simp_rw [Matrix.det_apply']
  unfold actualDeterminantRate
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  have E:=HasDerivAt.fun_finsetProd (u:=(univ:Finset J)) (fun i _=>D (σ i) i)
  rw [M0] at E
  exact E.congr_deriv (by simp only [smul_eq_mul,mul_comm])

def actualVectorEntryLogRate(x v:Fin N→ℂ)(i j:Fin N):ℂ:=
  if j=i then 0 else -chiralSlope (x j/x i)*(v j-v i)

def actualVectorWeylLogRate(x v:Fin N→ℂ):ℂ:=∑i:Fin N,∑j:Fin N,actualVectorEntryLogRate x v i j

theorem actual_vector_entry_log_derivative {xt:ℂ→Fin N→ℂ}{x v:Fin N→ℂ}
    (X0:xt 0=x)(D:∀a:Fin N,HasDerivAt (fun t=>xt t a) (x a*v a) 0)
    (nx:∀a,x a≠0)(I:Function.Injective x)(i j:Fin N):
    HasDerivAt (fun t=>vectorEntry (xt t) i j) (vectorEntry x i j*actualVectorEntryLogRate x v i j) 0:=by
  by_cases E:j=i
  · simpa [vectorEntry,actualVectorEntryLogRate,E] using (hasDerivAt_const (0:ℂ) (1:ℂ))
  · have V:=((D j).div (D i) (by rw [X0];exact nx i))
    rw [X0] at V
    have W:HasDerivAt (fun t=>xt t j/xt t i) ((x j/x i)*(v j-v i)) 0:=by
      apply V.congr_deriv
      field_simp [nx i] <;>ring
    simp only [vectorEntry,actualVectorEntryLogRate,if_neg E]
    have R:1-x j/x i≠0:=by
      intro H
      exact E (I ((div_eq_one_iff_eq (nx i)).mp (sub_eq_zero.mp H).symm))
    apply (W.const_sub (1:ℂ)).congr_deriv
    unfold chiralSlope
    field_simp [R] <;>ring

theorem actual_vector_weyl_log_derivative {xt:ℂ→Fin N→ℂ}{x v:Fin N→ℂ}
    (X0:xt 0=x)(D:∀a:Fin N,HasDerivAt (fun t=>xt t a) (x a*v a) 0)
    (nx:∀a,x a≠0)(I:Function.Injective x):
    HasDerivAt (fun t=>vectorWeyl (xt t)) (vectorWeyl x*actualVectorWeylLogRate x v) 0:=by
  let f(i j:Fin N)(t:ℂ):ℂ:=vectorEntry (xt t) i j
  let d(i j:Fin N):ℂ:=actualVectorEntryLogRate x v i j
  have E(i j:Fin N):HasDerivAt (f i j) (f i j 0*d i j) 0:=by
    simpa only [f,d,X0] using actual_vector_entry_log_derivative X0 D nx I i j
  have F(i:Fin N):HasDerivAt (fun t=>∏j:Fin N,f i j t)
      ((∏j:Fin N,f i j 0)*(∑j:Fin N,d i j)) 0:=
    finite_product_log_derivative (f i) (d i) (E i)
  have W:=finite_product_log_derivative (fun i t=>∏j:Fin N,f i j t) (fun i=>∑j:Fin N,d i j) F
  simpa only [f,d,X0,vectorWeyl,actualVectorWeylLogRate] using W

def actualPhysicalGaugeLogRate(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(h:Flavors):ℂ:=
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  actualDeterminantRate J (actualLogJacobianRate Y z w h)/J.det-
    actualVectorWeylLogRate (lowerTuple z) (lowerTuple w)-
    actualVectorWeylLogRate (upperTuple z) (upperTuple w)

theorem actual_physical_gauge_log_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (S:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))):
    HasDerivAt (fun t=>physicalGaugeFactor k (τt t) (Yt t) (zt t))
      (physicalGaugeFactor k τ Y z*actualPhysicalGaugeLogRate k Y z w h) 0:=by
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  let Jt(t:ℂ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
    originalJacobian k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))
  have J0:Jt 0=J:=by
    unfold Jt J
    rw [τ0,Y0,z0,original_on_solutions R.1.2.2.2]
  have Jnz:J.det≠0:=by
    have H:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
      intro E;apply R.2;simp [handleElement,E]
    rw [original_on_solutions R.1.2.2.2] at H
    exact H
  have JM:=actual_matrix_determinant_derivative J0 (actual_ordinary_jacobian_entry_path_derivative
    (k:=k) Y0 z0 ny D V R.1.2.2.1 S)
  let x:=lowerTuple z
  let y:=upperTuple z
  let xt(t:ℂ):Fin N→ℂ:=lowerTuple (zt t)
  let yt(t:ℂ):Fin N→ℂ:=upperTuple (zt t)
  let wx:=lowerTuple w
  let wy:=upperTuple w
  have X0:xt 0=x:=by rw [show xt 0=lowerTuple (zt 0) from rfl,z0]
  have Y0':yt 0=y:=by rw [show yt 0=upperTuple (zt 0) from rfl,z0]
  have WX:=actual_vector_weyl_log_derivative X0 (fun i=>V (.inl i)) R.1.2.2.1.1 R.1.1
  have WY:=actual_vector_weyl_log_derivative Y0' (fun j=>V (.inr j)) R.1.2.2.1.2.1 R.1.2.1
  have Wnz:vectorWeyl x*vectorWeyl y≠0:=mul_ne_zero
    (Star.OddChain.vector_weyl_nonzero_of_distinct _ R.1.1 R.1.2.2.1.1)
    (Star.OddChain.vector_weyl_nonzero_of_distinct _ R.1.2.1 R.1.2.2.1.2.1)
  have E:=JM.div (WX.mul WY) (by change vectorWeyl (xt 0)*vectorWeyl (yt 0)≠0;rw [X0,Y0'];exact Wnz)
  apply E.congr_deriv
  simp only [Pi.mul_apply,X0,Y0',J0]
  unfold physicalGaugeFactor actualPhysicalGaugeLogRate
  rw [original_on_solutions R.1.2.2.2]
  change _=J.det/(vectorWeyl x*vectorWeyl y)*
    (actualDeterminantRate J (actualLogJacobianRate Y z w h)/J.det-
      actualVectorWeylLogRate x wx-actualVectorWeylLogRate y wy)
  simp only [wx,wy,lowerTuple,upperTuple]
  field_simp [Jnz,(mul_ne_zero_iff.mp Wnz).1,(mul_ne_zero_iff.mp Wnz).2] <;>ring_nf <;>rfl

#print axioms actual_matrix_determinant_derivative
#print axioms actual_vector_weyl_log_derivative
#print axioms actual_physical_gauge_log_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
