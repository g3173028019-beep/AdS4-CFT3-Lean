import AdS4CFT3.TwistedABJMPhysicalWeylExtension
/-! # Unsquared physical gauge/Hessian factor in quotient coordinates
The localization gauge factor uses the ordinary original Bethe
determinant divided by the two complete vector Weyl products,
without taking norms or square roots. The already verified
Cartan×Weyl identity gives its exact quotient expression
including the physical Cartan monomial. This is the suitable
gauge factor for arbitrary genus and integer magnetic twists,
not just for the universal genus-three square. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

def physicalGaugeFactor(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det/
    (vectorWeyl (lowerTuple z)*vectorWeyl (upperTuple z))

def quotientDetFactor(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y (coefficientMap z)).det/
    (∏u:CoeffIndex N,clearedDenominatorRows Y z u)

def extendedGaugeFactor(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):ℂ:=
  cartanWeight (lowerTuple z) (upperTuple z)*quotientDetFactor k τ Y z

theorem original_gauge_factor_quotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    {z:CoeffPoint N}(X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k τ Y z=extendedGaugeFactor k τ Y z:=by
  have E:=true_original_determinant_factor ny B z X Z R S
  have W:vectorWeyl (lowerTuple z)*vectorWeyl (upperTuple z)≠0:=
    mul_ne_zero (Star.OddChain.vector_weyl_nonzero_of_distinct _ X R.1)
      (Star.OddChain.vector_weyl_nonzero_of_distinct _ Z R.2.1)
  have D:(∏u:CoeffIndex N,clearedDenominatorRows Y z u)≠0:=
    prod_ne_zero_iff.mpr (fun u _=>genuine_denominator_rows_nonzero R u)
  unfold physicalGaugeFactor extendedGaugeFactor quotientDetFactor
  rw [original_on_solutions S]
  unfold fullDenominator at E
  rw [←mul_div_assoc]
  apply (div_eq_div_iff W D).mpr
  linear_combination E

theorem extended_gauge_continuousAt(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0)
    (D:∀i j:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j))≠0):
    ContinuousAt (fun q:JointParam N=>extendedGaugeFactor k τ q.1 q.2) p:=by
  have flavor:ContinuousAt (fun q:JointParam N=>(q.1 0*q.1 1)^(N*N)) p:=by fun_prop
  have det:=quotient_physical_det_continuousAt k τ p ny
  have denom:ContinuousAt (fun q:JointParam N=>∏u:CoeffIndex N,clearedDenominatorRows q.1 q.2 u) p:=
    (physical_denominator_product_continuous N).continuousAt
  have DN:(∏u:CoeffIndex N,clearedDenominatorRows p.1 p.2 u)≠0:=by
    apply prod_ne_zero_iff.mpr
    rintro (i|j) _
    · change (∏j:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))≠0
      exact prod_ne_zero_iff.mpr (fun j _=>D i j)
    · change (∏i:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))≠0
      exact prod_ne_zero_iff.mpr (fun i _=>D i j)
  have cartan:ContinuousAt (fun q:JointParam N=>cartanWeight (lowerTuple q.2) (upperTuple q.2)) p:=by
    unfold cartanWeight lowerTuple upperTuple
    fun_prop
  unfold extendedGaugeFactor quotientDetFactor
  exact cartan.mul ((flavor.mul det).div denom DN)

theorem actual_gauge_through_pure_Weyl_limit {ι:Type*}{F:Filter ι}
    (k:ℕ)(τ:ℂ)(Y:ι→Flavors)(z:ι→CoeffPoint N)(Y₀:Flavors)(z₀:CoeffPoint N)
    (HY:Tendsto Y F (𝓝 Y₀))(HZ:Tendsto z F (𝓝 z₀))
    (ny:∀a,Y₀ a≠0)(D:∀i j:Fin N,edgeDen Y₀ (z₀ (.inl i)) (z₀ (.inr j))≠0)
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (R:∀ᶠt in F,configurationRegular (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (W:∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t))):
    Tendsto (fun t=>physicalGaugeFactor k τ (Y t) (z t)) F
      (𝓝 (extendedGaugeFactor k τ Y₀ z₀)):=by
  have T:=((extended_gauge_continuousAt k τ (Y₀,z₀) ny D).tendsto).comp (HY.prodMk_nhds HZ)
  apply T.congr'
  filter_upwards [B,S,R,W] with t HB HS HR HW
  exact (original_gauge_factor_quotient HB.2 HB.1 HW.1 HW.2 HR HS).symm

#print axioms original_gauge_factor_quotient
#print axioms actual_gauge_through_pure_Weyl_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
