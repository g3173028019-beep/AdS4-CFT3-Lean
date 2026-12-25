import AdS4CFT3.TwistedABJMPrincipalGeneralNonzeroLimit
import AdS4CFT3.TwistedABJMQuotientRepeatedDivisibility
import AdS4CFT3.TwistedABJMReducedCollisionCertificate
/-! # Actual all-rank pure-Weyl polynomial certificate
The independent pure-Weyl boundary condition in the general
signed-index continuity theorem can be certified through the
true scalar row polynomials and their derivatives. At any
matter-regular quotient zero with nonzero quotient determinant,
a repeated lower or upper gauge root forces a common root of
the corresponding actual cleared row and its derivative.
The product of actual matter denominators is nonzero there.
A gcd dividing a power of that denominator product is sufficient
to exclude each repeated root. This is an exact checkable
higher-rank certificate, not an assumption that the quotient
determinant mechanically vanishes at any Weyl collision. -/
noncomputable section
open scoped Classical Polynomial Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial Matrix

def lowerActualDenPolynomial {N:ℕ}(Y:Flavors)(η:Fin N→ℂ):ℂ[X]:=
  ∏j:Fin N,(C (Y 0)*X-C (η j))*(C (Y 1)*X-C (η j))
def upperActualDenPolynomial {N:ℕ}(Y:Flavors)(ξ:Fin N→ℂ):ℂ[X]:=
  ∏i:Fin N,(C (Y 0*ξ i)-X)*(C (Y 1*ξ i)-X)

theorem actual_lower_den_nonzero {N:ℕ}{Y:Flavors}{ξ η:Fin N→ℂ}
    (R:configurationRegular Y ξ η)(i:Fin N):
    (lowerActualDenPolynomial Y η).eval (ξ i)≠0:=by
  simp only [lowerActualDenPolynomial,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
  exact prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)

theorem actual_upper_den_nonzero {N:ℕ}{Y:Flavors}{ξ η:Fin N→ℂ}
    (R:configurationRegular Y ξ η)(j:Fin N):
    (upperActualDenPolynomial Y ξ).eval (η j)≠0:=by
  simp only [upperActualDenPolynomial,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
  exact prod_ne_zero_iff.mpr (fun i _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)

def PureWeylGcdCertificateAtRank(N k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)→
    quotientRows k τ Y (coefficientMap z)=0→
    (quotientJacobian k τ Y (coefficientMap z)).det≠0→
    let P:=lowerRowPolynomial k Y (upperTuple z)
    let Q:=upperRowPolynomial k τ Y (lowerTuple z)
    (∃m:ℕ,gcd P P.derivative∣(lowerActualDenPolynomial Y (upperTuple z))^m)∧
      (∃m:ℕ,gcd Q Q.derivative∣(upperActualDenPolynomial Y (lowerTuple z))^m)

theorem pureWeyl_general_gcd_certificate_sufficient {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(G:PureWeylGcdCertificateAtRank N k τ Y):
    pureWeylBoundaryExcludedAtRank N k τ Y:=by
  intro z R H D
  let P:=lowerRowPolynomial k Y (upperTuple z)
  let Q:=upperRowPolynomial k τ Y (lowerTuple z)
  obtain ⟨PL,PU⟩:=quotient_zero_full_original_divisibility ny B z H
  obtain ⟨⟨m,G1⟩,⟨n,G2⟩⟩:=G z R H D
  constructor
  · intro i j eq
    by_contra ne
    have E:(X-C (lowerTuple z i))^2∣P:=two_distinct_labels_force_square_dvd _ ne eq PL
    obtain ⟨A,B⟩:=double_root_derivative_zero E
    exact actual_lower_den_nonzero R i
      (gcd_power_den_excludes_common_regular_root P P.derivative _ m G1 _ A B)
  · intro i j eq
    by_contra ne
    have E:(X-C (upperTuple z i))^2∣Q:=two_distinct_labels_force_square_dvd _ ne eq PU
    obtain ⟨A,B⟩:=double_root_derivative_zero E
    exact actual_upper_den_nonzero R i
      (gcd_power_den_excludes_common_regular_root Q Q.derivative _ n G2 _ A B)

#print axioms pureWeyl_general_gcd_certificate_sufficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
