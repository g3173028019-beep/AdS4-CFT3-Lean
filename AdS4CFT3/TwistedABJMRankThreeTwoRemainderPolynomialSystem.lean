import AdS4CFT3.TwistedABJMRankThreePureWeylNullstellensatzBridge
import AdS4CFT3.TwistedABJMRankThreePureWeylBothRemaindersConverse
/-! # Exact seven-polynomial presentation of repeated-node rank-three quotient zeros

Unlike the derivative/singleton necessary test, the three
remaining coefficients of the second normalized remainder
retain even a triple repeated root. Both full remainders
have degree strictly less than three, so vanishing of their
six scalar coefficients is equivalent to the simultaneous
full characteristic divisibilities. The seventh equation
inverts all five necessary physical nonzero factors.
Everything is natural under ring homomorphisms, including
the monic polynomial remainder operation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset
variable {R S:Type*}[CommRing R][CommRing S]

def certRootScaled(s1 s2 s3 c:R):R[X]:=X^3-C (c*s1)*X^2+C (c^2*s2)*X-C (c^3*s3)
def certVariableScaled(s1 s2 s3 c:R):R[X]:=C (c^3)*X^3-C (c^2*s1)*X^2+C (c*s2)*X-C s3

def certRepeatedSidePolynomial(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):R[X]:=
  let f:=if upper then certVariableScaled else certRootScaled
  let g:=if upper then certRootScaled else certVariableScaled
  C (certMatterDen upper Y s1 s2 s3 1*(Y 0*Y 1)^3)*X*
    f s1 s2 s3 (Y 2)*f s1 s2 s3 (Y 3)-
      C (certMatterNum upper Y s1 s2 s3 1)*g s1 s2 s3 (Y 0)*g s1 s2 s3 (Y 1)

def certRepeatedCubic(t:R):R[X]:=(X-1)^2*(X-C t)

theorem cert_repeated_cubic_monic(t:R):(certRepeatedCubic t).Monic:=by
  unfold certRepeatedCubic
  exact (monic_X_sub_C (1:R) |>.pow 2).mul (monic_X_sub_C t)

theorem cert_repeated_cubic_natDegree [Nontrivial R](t:R):(certRepeatedCubic t).natDegree=3:=by
  unfold certRepeatedCubic
  have A:(X-1:R[X]).Monic:=by simpa only [C_1] using monic_X_sub_C (1:R)
  have B:((X-1:R[X])^2).Monic:=A.pow 2
  rw [B.natDegree_mul (monic_X_sub_C t),natDegree_X_sub_C,A.natDegree_pow]
  simp [show (X-1:R[X]).natDegree=1 from by simpa only [C_1] using natDegree_X_sub_C (1:R)]

theorem cert_root_scaled_map(φ:R→+*S)(s1 s2 s3 c:R):
    (certRootScaled s1 s2 s3 c).map φ=certRootScaled (φ s1) (φ s2) (φ s3) (φ c):=by
  simp [certRootScaled]

theorem cert_variable_scaled_map(φ:R→+*S)(s1 s2 s3 c:R):
    (certVariableScaled s1 s2 s3 c).map φ=certVariableScaled (φ s1) (φ s2) (φ s3) (φ c):=by
  simp [certVariableScaled]

theorem cert_repeated_side_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):
    (certRepeatedSidePolynomial upper Y s1 s2 s3).map φ=
      certRepeatedSidePolynomial upper (φ∘Y) (φ s1) (φ s2) (φ s3):=by
  cases upper <;> simp [certRepeatedSidePolynomial,cert_root_scaled_map,cert_variable_scaled_map,
    certMatterNum,certMatterDen,certLetter,certCartan,Function.comp_apply]

theorem cert_repeated_cubic_map(φ:R→+*S)(t:R):
    (certRepeatedCubic t).map φ=certRepeatedCubic (φ t):=by
  simp [certRepeatedCubic]

def twoRemainderEquationValues(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R):Fin 7→R:=
  let p:=certReducedPolynomial upper Y s1 s2 s3%ₘcertCubic s1 s2 s3
  let q:=certRepeatedSidePolynomial upper Y s1 s2 s3%ₘcertRepeatedCubic s3
  ![p.coeff 0,p.coeff 1,p.coeff 2,q.coeff 0,q.coeff 1,q.coeff 2,
    v*certSingularProduct upper Y s1 s2 s3-1]

theorem two_remainder_equations_map [Nontrivial R](φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R)(i:Fin 7):
    φ (twoRemainderEquationValues upper Y s1 s2 s3 v i)=
      twoRemainderEquationValues upper (φ∘Y) (φ s1) (φ s2) (φ s3) (φ v) i:=by
  have P:(certReducedPolynomial upper Y s1 s2 s3%ₘcertCubic s1 s2 s3).map φ=
      certReducedPolynomial upper (φ∘Y) (φ s1) (φ s2) (φ s3)%ₘcertCubic (φ s1) (φ s2) (φ s3):=by
    rw [map_modByMonic φ (cert_cubic_monic s1 s2 s3),cert_reduced_polynomial_map,cert_cubic_map]
  have Q:(certRepeatedSidePolynomial upper Y s1 s2 s3%ₘcertRepeatedCubic s3).map φ=
      certRepeatedSidePolynomial upper (φ∘Y) (φ s1) (φ s2) (φ s3)%ₘcertRepeatedCubic (φ s3):=by
    rw [map_modByMonic φ (cert_repeated_cubic_monic s3),cert_repeated_side_map,cert_repeated_cubic_map]
  fin_cases i <;> simp [twoRemainderEquationValues,←coeff_map,P,Q,cert_singular_product_map]

def rankThreeTwoRemainderPolynomials(upper:Bool)(Y:Flavors):Fin 7→PureWeylCertificatePolynomial:=
  twoRemainderEquationValues upper (MvPolynomial.C∘Y)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

theorem rank_three_two_remainder_eval(upper:Bool)(Y:Flavors)(v:Fin 4→ℂ)(i:Fin 7):
    (MvPolynomial.eval v) (rankThreeTwoRemainderPolynomials upper Y i)=
      twoRemainderEquationValues upper Y (v 0) (v 1) (v 2) (v 3) i:=by
  unfold rankThreeTwoRemainderPolynomials
  rw [two_remainder_equations_map]
  simp [Function.comp_def]

theorem cert_repeated_side_actual_lower(Y:Flavors)(s1 s2 s3:ℂ):
    certRepeatedSidePolynomial false Y s1 s2 s3=rankThreeRepeatedLowerSidePolynomial Y 1 s1 s2 s3:=by
  have E:=cubic_scaled_products_one Y s1 s2 s3
  unfold certRepeatedSidePolynomial rankThreeRepeatedLowerSidePolynomial
  simp only [Bool.false_eq_true,if_false,cert_lower_matter_num,cert_lower_matter_den,E.1,E.2,pow_one]
  rfl

theorem cert_repeated_side_actual_upper(Y:Flavors)(s1 s2 s3:ℂ):
    certRepeatedSidePolynomial true Y s1 s2 s3=rankThreeRepeatedUpperSidePolynomial Y 1 s1 s2 s3:=by
  have E:=cubic_inverse_scaled_products_one Y s1 s2 s3
  unfold certRepeatedSidePolynomial rankThreeRepeatedUpperSidePolynomial
  simp only [if_true,cert_upper_matter_num,cert_upper_matter_den,E.1,E.2,pow_one]
  rfl

theorem remainder_zero_iff_first_three_coefficients {p q:ℂ[X]}(mq:q.Monic)(D:q.natDegree=3):
    p%ₘq=0↔(p%ₘq).coeff 0=0∧(p%ₘq).coeff 1=0∧(p%ₘq).coeff 2=0:=by
  constructor
  · intro E;rw [E];simp
  · rintro ⟨h0,h1,h2⟩
    have ne:q≠1:=by intro E;rw [E,natDegree_one] at D;omega
    have G:=natDegree_modByMonic_lt p mq ne
    rw [D] at G
    ext j
    rw [coeff_zero]
    by_cases J:j<3
    · interval_cases j <;> assumption
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem two_remainder_equations_iff(upper:Bool)(Y:Flavors)(s1 s2 s3 v:ℂ):
    (∀i:Fin 7,twoRemainderEquationValues upper Y s1 s2 s3 v i=0)↔
      certReducedPolynomial upper Y s1 s2 s3%ₘcertCubic s1 s2 s3=0∧
      certRepeatedSidePolynomial upper Y s1 s2 s3%ₘcertRepeatedCubic s3=0∧
      v*certSingularProduct upper Y s1 s2 s3=1:=by
  have A:(certCubic s1 s2 s3:ℂ[X]).natDegree=3:=by unfold certCubic;compute_degree!
  rw [remainder_zero_iff_first_three_coefficients (cert_cubic_monic s1 s2 s3) A,
    remainder_zero_iff_first_three_coefficients (cert_repeated_cubic_monic s3) (cert_repeated_cubic_natDegree s3)]
  constructor
  · intro H
    exact ⟨⟨H 0,H 1,H 2⟩,⟨H 3,H 4,H 5⟩,sub_eq_zero.mp (H 6)⟩
  · rintro ⟨⟨p0,p1,p2⟩,⟨q0,q1,q2⟩,V⟩ i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact q0
    · exact q1
    · exact q2
    · exact sub_eq_zero.mpr V

#print axioms rank_three_two_remainder_eval
#print axioms two_remainder_equations_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
