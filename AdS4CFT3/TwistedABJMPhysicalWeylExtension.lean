import AdS4CFT3.TwistedABJMQuotientWeylCancellation
import AdS4CFT3.TwistedABJMJointQuotientSmooth
/-! # Genuine physical genus-three weights extend through pure Weyl collisions
The exact quotient expression is continuous as long as its actual
matter denominator factors stay nonzero. Since the quotient
Jacobian is smooth jointly in chemicals and monic coefficients,
a convergent genuine distinct-root physical family has a finite
handle limit even if arbitrarily many same-node roots coalesce.
No injectivity or nonvanishing quotient determinant is required
at the boundary; actual weights may tend to zero. The separate
possibility of finite chiral pole strata is not excluded here. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

theorem physical_chiral_product_continuous(N:ℕ):
    Continuous (fun p:JointParam N=>chiralNumerator p.1 (lowerTuple p.2) (upperTuple p.2)):=by
  unfold chiralNumerator fourChirals lowerTuple upperTuple
  fun_prop

theorem physical_denominator_product_continuous(N:ℕ):
    Continuous (fun p:JointParam N=>∏u:CoeffIndex N,clearedDenominatorRows p.1 p.2 u):=by
  have A(i j:Fin N):Continuous (fun p:JointParam N=>edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j))) :=by
    unfold edgeDen;fun_prop
  have L(u:CoeffIndex N):Continuous (fun p:JointParam N=>clearedDenominatorRows p.1 p.2 u):=by
    rcases u with i|j
    · change Continuous (fun p:JointParam N=>∏j:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))
      exact continuous_finsetProd univ (fun j _=>A i j)
    · change Continuous (fun p:JointParam N=>∏i:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))
      exact continuous_finsetProd univ (fun i _=>A i j)
  exact continuous_finsetProd _ (fun u _=>L u)

theorem quotient_physical_det_continuousAt(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0):
    ContinuousAt (fun q:JointParam N=>(quotientJacobian k τ q.1 (coefficientMap q.2)).det) p:=by
  have C:ContinuousAt (fun q:JointParam N=>(q.1,coefficientMap q.2)) p:=
    continuousAt_fst.prodMk ((coefficient_map_contDiff N).continuous.continuousAt.comp continuousAt_snd)
  have D:Continuous (fun m:Matrix (CoeffIndex N) (CoeffIndex N) ℂ=>m.det):=by
    simp_rw [Matrix.det_apply']
    fun_prop
  have Q:ContinuousAt (fun q:JointParam N=>quotientJacobian k τ q.1 q.2) (p.1,coefficientMap p.2):=
    quotientJacobian_joint_continuousAt k τ (p.1,coefficientMap p.2) ny
  have E:ContinuousAt (fun q:JointParam N=>quotientJacobian k τ q.1 (coefficientMap q.2)) p:=ContinuousAt.comp' (f:=fun q:JointParam N=>(q.1,coefficientMap q.2)) Q C
  exact ContinuousAt.comp' (f:=fun q:JointParam N=>quotientJacobian k τ q.1 (coefficientMap q.2)) D.continuousAt E

theorem extended_Weyl_handle_continuousAt(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0)
    (D:∀i j:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j))≠0):
    ContinuousAt (fun q:JointParam N=>extendedWeylHandle k τ q.1 q.2) p:=by
  have flavor:ContinuousAt (fun q:JointParam N=>(q.1 0*q.1 1)^(N*N)) p:=by fun_prop
  have quotient:=quotient_physical_det_continuousAt k τ p ny
  have chirals:ContinuousAt (fun q:JointParam N=>chiralNumerator q.1 (lowerTuple q.2) (upperTuple q.2)) p:=
    (physical_chiral_product_continuous N).continuousAt
  have denom:ContinuousAt (fun q:JointParam N=>(∏u:CoeffIndex N,clearedDenominatorRows q.1 q.2 u)^2) p:=
    (physical_denominator_product_continuous N).continuousAt.pow _
  have dn:(∏u:CoeffIndex N,clearedDenominatorRows p.1 p.2 u)^2≠0:=by
    apply pow_ne_zero _ (prod_ne_zero_iff.mpr _)
    rintro (i|j) _
    · change (∏j:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))≠0
      exact prod_ne_zero_iff.mpr (fun j _=>D i j)
    · change (∏i:Fin N,edgeDen p.1 (p.2 (.inl i)) (p.2 (.inr j)))≠0
      exact prod_ne_zero_iff.mpr (fun i _=>D i j)
  unfold extendedWeylHandle
  exact (((continuousAt_const.mul ((flavor.mul quotient).pow 2)).mul chirals).div denom dn)

theorem actual_handle_through_pure_Weyl_limit {ι:Type*}{F:Filter ι}
    (k:ℕ)(τ:ℂ)(Y:ι→Flavors)(z:ι→CoeffPoint N)(Y₀:Flavors)(z₀:CoeffPoint N)
    (HY:Tendsto Y F (𝓝 Y₀))(HZ:Tendsto z F (𝓝 z₀))
    (ny:∀a,Y₀ a≠0)(D:∀i j:Fin N,edgeDen Y₀ (z₀ (.inl i)) (z₀ (.inr j))≠0)
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (R:∀ᶠt in F,configurationRegular (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (W:∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t))):
    Tendsto (fun t=>handleElement k τ (Y t) (lowerTuple (z t)) (upperTuple (z t))) F
      (𝓝 (extendedWeylHandle k τ Y₀ z₀)):=by
  have T:=((extended_Weyl_handle_continuousAt k τ (Y₀,z₀) ny D).tendsto).comp (HY.prodMk_nhds HZ)
  apply T.congr'
  filter_upwards [B,S,R,W] with t HB HS HR HW
  exact (true_genus_three_handle_quotient HB.2 HB.1 (z t) HW.1 HW.2 HR HS).symm

#print axioms actual_handle_through_pure_Weyl_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
