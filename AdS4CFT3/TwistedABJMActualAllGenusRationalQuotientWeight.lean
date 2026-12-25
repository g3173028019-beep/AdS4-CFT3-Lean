import AdS4CFT3.TwistedABJMActualQuotientRamondResultants

/-! # Actual branch-free all-genus rational quotient weight

Balanced magnetic flux makes the total common half-Cartan
exponent 2(1−g). Its square is the physical Cartan weight,
which cancels the Cartan factor in the original unsquared
gauge determinant to the power g−1 exactly. The remaining
full signed weight is a rational expression in the true
symmetric quotient Jacobian and four individual literal
resultants. This is the expression suitable for finite
algebraic exact summation; no sign or absolute-value
replacement and no auxiliary square roots of the Cartan
coordinates remain.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualRationalGaugeQuotient(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N):ℂ:=
  (Y 0*Y 1)^(N*N)*(quotientJacobian k τ Y c).det/
    (actualRamondFlavorResultant Y c 0*actualRamondFlavorResultant Y c 1)^2

def actualRationalRamondQuotient(Y H:Flavors)(c:CoeffPoint N)(a:Fin 4):ℂ:=
  actualRamondFlavorConstant H a^(N*N)/actualRamondFlavorResultant Y c a

def actualAllGenusRationalQuotientWeight(g:ℕ)(n:Fin 4→ℤ)
    (k:ℕ)(τ:ℂ)(Y H:Flavors)(c:CoeffPoint N):ℂ:=
  (actualRationalGaugeQuotient k τ Y c)^((g:ℤ)-1)*
    ∏a:Fin 4,(actualRationalRamondQuotient Y H c a)^(1-(g:ℤ)-n a)

theorem actual_ramond_resultant_denominator_rows(Y:Flavors)(z:CoeffPoint N):
    (∏u:CoeffIndex N,clearedDenominatorRows Y z u)=
      (actualRamondFlavorResultant Y (coefficientMap z) 0*actualRamondFlavorResultant Y (coefficientMap z) 1)^2:=by
  rw [actual_denominator_complete_pairs]
  simp only [actual_ramond_flavor_resultant_complete_pairs,actualRamondFlavorScale]
  change (∏i:Fin N,∏j:Fin N,edgeDen Y (lowerTuple z i) (upperTuple z j))^2=
    ((∏i:Fin N,∏j:Fin N,(Y 0*lowerTuple z i-upperTuple z j))*
      (∏i:Fin N,∏j:Fin N,(Y 1*lowerTuple z i-upperTuple z j)))^2
  unfold edgeDen
  simp only [prod_mul_distrib]

theorem actual_rational_quotient_gauge_factor(ny:∀a,Y a≠0)(B:balanced Y)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    physicalGaugeFactor k τ Y z=cartanWeight (lowerTuple z) (upperTuple z)*
      actualRationalGaugeQuotient k τ Y (coefficientMap z):=by
  rw [original_gauge_factor_quotient ny B V.1 V.2.1 V.2.2.1 V.2.2.2]
  unfold extendedGaugeFactor quotientDetFactor actualRationalGaugeQuotient
  rw [actual_ramond_resultant_denominator_rows]

theorem actual_rational_quotient_lifted_weight(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z)(p q:Fin N→ℂ)
    (P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j):
    actualAllGenusLiftedTerm g n k τ Y H z p q=
      actualAllGenusRationalQuotientWeight g n k τ Y H (coefficientMap z):=by
  let C:=cartanWeight (lowerTuple z) (upperTuple z)
  let L:=actualHalfCartanProduct p q
  let D:=actualRationalGaugeQuotient k τ Y (coefficientMap z)
  let M(a:Fin 4):ℂ:=actualRationalRamondQuotient Y H (coefficientMap z) a
  let m(a:Fin 4):ℤ:=1-(g:ℤ)-n a
  have R:=V.2.2.1
  have Cn:C≠0:=by
    unfold C cartanWeight
    exact prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (mul_ne_zero (R.1 i) (R.2.1 i)))
  have L2:L^2=C:=actual_half_cartan_square p q (lowerTuple z) (upperTuple z) P Q
  have Ln:L≠0:=fun E=>Cn (by rw [←L2,E,zero_pow (by decide)])
  have G:physicalGaugeFactor k τ Y z=C*D:=actual_rational_quotient_gauge_factor ny B V
  have E(a:Fin 4):liftedMatterProducts H p q a=M a*L:=actual_ramond_flavor_lifted_product HL R p q P Q a
  have powprod(s:Finset (Fin 4)):(∏a∈s,L^m a)=L^(∑a∈s,m a):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s h ih=>rw [prod_insert h,ih,sum_insert h,zpow_add₀ Ln]
  have Lp:(∏a:Fin 4,L^m a)=C^(1-(g:ℤ)):=by
    rw [powprod,show (∑a:Fin 4,m a)=2*(1-(g:ℤ)) from balanced_magnetic_total_exponent g n Bn,
      _root_.zpow_mul,show L^(2:ℤ)=C by simpa using L2]
  unfold actualAllGenusLiftedTerm actualAllGenusRationalQuotientWeight
  rw [G]
  simp_rw [E,mul_zpow,prod_mul_distrib]
  change (C^((g:ℤ)-1)*D^((g:ℤ)-1))*((∏a:Fin 4,M a^m a)*(∏a:Fin 4,L^m a))=
    D^((g:ℤ)-1)*(∏a:Fin 4,M a^m a)
  rw [Lp]
  calc
    _=(D^((g:ℤ)-1)*(∏a:Fin 4,M a^m a))*(C^((g:ℤ)-1)*C^(1-(g:ℤ))):=by ring
    _=_:=by rw [←zpow_add₀ Cn,show ((g:ℤ)-1)+(1-(g:ℤ))=0 by ring,zpow_zero,mul_one]

theorem actual_rational_quotient_root_weight(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):
    rootRepresentativeWeight g n k τ Y H z=
      actualAllGenusRationalQuotientWeight g n k τ Y H (coefficientMap z):=
  actual_rational_quotient_lifted_weight ny B HL g n Bn V
    (chosenLowerGaugeLift z) (chosenUpperGaugeLift z) (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z)

theorem actual_all_genus_signed_index_rational_quotient(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑c:ActiveQuotientPoint N k τ Y,actualAllGenusRationalQuotientWeight g n k τ Y H c.val:=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [original_active_all_genus_sum_is_quotient g n Bn N k τ ny B H]
  apply sum_congr rfl
  intro c _
  let z:=activeQuotientRepresentative ny B c
  change rootRepresentativeWeight g n k τ Y H z.val=_
  rw [actual_rational_quotient_root_weight ny B HL g n Bn z.property.1,activeQuotientRepresentative_spec]

#print axioms actual_rational_quotient_root_weight
#print axioms actual_all_genus_signed_index_rational_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
