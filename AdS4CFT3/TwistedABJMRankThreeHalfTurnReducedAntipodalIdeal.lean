import AdS4CFT3.TwistedABJMRankThreeHalfTurnPairedFlavorUpperBoundary
import AdS4CFT3.TwistedABJMQuotientWeylMultiplicityOrbit
/-! # Exact smaller saturated ideal excludes the antipodal physical subbranch

Tie the actual paired-flavor boundary exclusion to the exact
five-variable reduced elimination system. For either orientation,
the seven genuine normalized equations reconstruct a regular
original quotient point with the precise full coefficient vector.
The same coefficients are explicitly those of the normalized
repeated triple (a,a,a s₃) and scaled opposite characteristic
roots. The general Weyl multiplicity chart transfers matter
regularity to these root tuples, even when the opposite node
also repeats. Thus a common zero with s₃=-1 would give exactly
the forbidden physical antipodal singleton. Adding the polynomial
X₂+1 to the reduced ideal makes it a unit ideal at every unit
paired-flavor specialization. This supplies a rigorous finite
algebraic certificate interface for one entire residual branch,
not a generic unit identity for the remaining five-variable system. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial Complex

def rankThreeNormalizedPhysicalTuple(upper:Bool)(scale t:ℂ)(r:Fin 3→ℂ):CoeffPoint 3:=
  let x:=fun i:Fin 3=>scale*repeatedNormalizedTuple t i
  let y:=fun i:Fin 3=>scale*r i
  if upper then joinTuples y x else joinTuples x y

theorem rank_three_normalized_tuple_coefficient_reconstruction(upper:Bool)(Y:Flavors)
    (s1 s2 s3 v:ℂ)(r:Fin 3→ℂ)(E1:ratioSymmOne r=s1)(E2:ratioSymmTwo r=s2)(E3:ratioSymmThree r=s3):
    let a:=normalizedCertificateScale upper Y s1 s2 s3 v
    coefficientMap (rankThreeNormalizedPhysicalTuple upper a s3 r)=normalizedCertificateCoefficients upper Y s1 s2 s3 v:=by
  dsimp only
  let a:=normalizedCertificateScale upper Y s1 s2 s3 v
  have L:=rank_three_repeated_tuple_coefficients a s3
  have U:=rank_three_scaled_characteristic_coefficients a r
  rw [E1,E2,E3] at U
  cases upper
  · change joinTuples (lowerCoefficients (characteristic (fun i=>a*repeatedNormalizedTuple s3 i)))
      (lowerCoefficients (characteristic (fun i=>a*r i)))=_
    rw [L,U]
    rfl
  · change joinTuples (lowerCoefficients (characteristic (fun i=>a*r i)))
      (lowerCoefficients (characteristic (fun i=>a*repeatedNormalizedTuple s3 i)))=_
    rw [L,U]
    rfl

theorem rank_three_normalized_actual_regular_tuple(upper:Bool){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (s1 s2 s3 v:ℂ)(E:∀i:Fin 7,twoRemainderEquationValues upper Y s1 s2 s3 v i=0)
    (r:Fin 3→ℂ)(E1:ratioSymmOne r=s1)(E2:ratioSymmTwo r=s2)(E3:ratioSymmThree r=s3):
    let a:=normalizedCertificateScale upper Y s1 s2 s3 v
    let z:=rankThreeNormalizedPhysicalTuple upper a s3 r
    configurationRegular Y (lowerTuple z) (upperTuple z)∧quotientRows 1 1 Y (coefficientMap z)=0:=by
  dsimp only
  have F:∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧coefficientMap z=normalizedCertificateCoefficients upper Y s1 s2 s3 v:=by
    cases upper
    · obtain ⟨z,R,Q,_,C⟩:=rank_three_lower_normalized_preserved_realization ny B s1 s2 s3 v E
      exact ⟨z,R,Q,C⟩
    · obtain ⟨z,R,Q,_,C⟩:=rank_three_upper_normalized_preserved_realization ny B s1 s2 s3 v E
      exact ⟨z,R,Q,C⟩
  obtain ⟨w,Rw,Qw,A⟩:=F
  have Z:=rank_three_normalized_tuple_coefficient_reconstruction upper Y s1 s2 s3 v r E1 E2 E3
  dsimp only at Z
  have C:coefficientMap w=coefficientMap (rankThreeNormalizedPhysicalTuple upper
    (normalizedCertificateScale upper Y s1 s2 s3 v) s3 r):=A.trans Z.symm
  exact ⟨(all_quotient_coefficient_fibers_regular_invariant C).mp Rw,by rw [←C];exact Qw⟩

theorem half_turn_antipodal_normalized_tuple_impossible {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (upper:Bool)(x:ℂ)(r:Fin 3→ℂ)
    (R:configurationRegular (halfTurnFlavor a b) (lowerTuple (rankThreeNormalizedPhysicalTuple upper x (-1) r))
      (upperTuple (rankThreeNormalizedPhysicalTuple upper x (-1) r)))
    (Q:quotientRows 1 1 (halfTurnFlavor a b) (coefficientMap (rankThreeNormalizedPhysicalTuple upper x (-1) r))=0):False:=by
  let z:=rankThreeNormalizedPhysicalTuple upper x (-1) r
  have X:=half_turn_actual_antipodal_singleton_exclusion Ua Ub z R Q
    (i:=0) (j:=1) (h:=2) (by decide) (by decide)
  cases upper
  · have nx:x≠0:=by
      have E:=R.1 0
      change x*1≠0 at E
      simpa only [mul_one] using E
    have L:lowerTuple z 0=lowerTuple z 1:=rfl
    apply X.1 L
    change x*(-1)/(x*1)=-1
    rw [mul_div_mul_left _ _ nx,div_one]
  · have nx:x≠0:=by
      have E:=R.2.1 0
      change x*1≠0 at E
      simpa only [mul_one] using E
    have U:upperTuple z 0=upperTuple z 1:=rfl
    apply X.2 U
    change x*(-1)/(x*1)=-1
    rw [mul_div_mul_left _ _ nx,div_one]

theorem half_turn_antipodal_seven_equations_no_zero {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (upper:Bool)(s1 s2 v:ℂ):
    ¬(∀i:Fin 7,twoRemainderEquationValues upper (halfTurnFlavor a b) s1 s2 (-1) v i=0):=by
  intro E
  have ha:a≠0:=by intro H;rw [H,norm_zero] at Ua;exact zero_ne_one Ua
  have hb:b≠0:=by intro H;rw [H,norm_zero] at Ub;exact zero_ne_one Ub
  let Y:=halfTurnFlavor a b
  obtain ⟨r,E1,E2,E3⟩:=rank_three_symmetric_cubic_realization s1 s2 (-1)
  let x:=normalizedCertificateScale upper Y s1 s2 (-1) v
  let z:=rankThreeNormalizedPhysicalTuple upper x (-1) r
  obtain ⟨R,Q⟩:=rank_three_normalized_actual_regular_tuple upper (half_turn_flavor_nonzero ha hb)
    (half_turn_flavor_balanced ha hb) s1 s2 (-1) v E r E1 E2 E3
  change configurationRegular Y (lowerTuple z) (upperTuple z) at R
  change quotientRows 1 1 Y (coefficientMap z)=0 at Q
  exact half_turn_antipodal_normalized_tuple_impossible Ua Ub upper x r R Q

abbrev RankThreeAntipodalBoundaryEquation:=RankThreeNonzeroWeightReducedEquation⊕Unit

def rankThreeAntipodalReducedEquations(upper:Bool)(Y:Flavors):
    RankThreeAntipodalBoundaryEquation→RankThreeNonzeroWeightReducedPolynomial
  | .inl i=>rankThreeNonzeroWeightReducedEquations upper Y i
  | .inr _=>MvPolynomial.X 2+1

theorem half_turn_antipodal_reduced_no_zero {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)(upper:Bool):
    ¬∃v:Fin 5→ℂ,∀i:RankThreeAntipodalBoundaryEquation,
      MvPolynomial.eval v (rankThreeAntipodalReducedEquations upper (halfTurnFlavor a b) i)=0:=by
  rintro ⟨v,V⟩
  have T:=V (.inr ())
  change MvPolynomial.eval v (MvPolynomial.X 2+1)=0 at T
  simp only [map_add,MvPolynomial.eval_X,map_one] at T
  have E:v 2=-1:=by linear_combination T
  apply half_turn_antipodal_seven_equations_no_zero Ua Ub upper (v 0) (v 1) (v 3)
  intro i
  have F:=V (.inl (.inl i))
  change MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper (halfTurnFlavor a b) (.inl i))=0 at F
  rw [rank_three_nonzero_weight_reduced_first_seven_eval,E] at F
  exact F

theorem half_turn_antipodal_reduced_unit_ideal {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)(upper:Bool):
    Ideal.span (Set.range (rankThreeAntipodalReducedEquations upper (halfTurnFlavor a b)))=⊤:=
  (finite_complex_polynomial_system_no_zero_iff_unit_ideal _).mp (half_turn_antipodal_reduced_no_zero Ua Ub upper)

theorem half_turn_antipodal_reduced_finite_identity {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)(upper:Bool):
    ∃A:RankThreeAntipodalBoundaryEquation→RankThreeNonzeroWeightReducedPolynomial,
      ∑i:RankThreeAntipodalBoundaryEquation,A i*rankThreeAntipodalReducedEquations upper (halfTurnFlavor a b) i=1:=
  (finite_complex_polynomial_no_zero_iff_identity _).mp (half_turn_antipodal_reduced_no_zero Ua Ub upper)

#print axioms half_turn_antipodal_seven_equations_no_zero
#print axioms half_turn_antipodal_reduced_finite_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
