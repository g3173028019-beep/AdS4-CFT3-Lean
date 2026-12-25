import AdS4CFT3.TwistedABJMPrincipalGeneralNonzeroLimit
import AdS4CFT3.TwistedABJMQuantitativeWeylCollision
/-! # A quantitative physical alternative to the pure-Weyl gcd certificate
The actual repeated-root logarithmic rows require at least
kδ²/2 total squared-modulus deviation along the opposite node
whenever all four normalized letters have gap δ. It is enough
that each individual row has its own positive pole separation
and total radial deviation below that bound. This is less
restrictive than a single uniform global radial collar and
provides an explicit physical sufficient condition for the
pure-Weyl boundary exclusion in the all-rank signed-index
continuity theorem. It is not asserted for large-N saddle
families or arbitrary quotient roots without verification. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Matrix

def lowerRadialNoCollision {N:ℕ}(Y:Flavors)(k:ℕ)(z:CoeffPoint N)(i:Fin N):Prop:=
  ∃δ:ℝ,0<δ∧
    (∀j a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖)∧
    ∑j:Fin N,|1-‖upperTuple z j/lowerTuple z i‖^2|<(k:ℝ)*δ^2/2
def upperRadialNoCollision {N:ℕ}(Y:Flavors)(k:ℕ)(z:CoeffPoint N)(j:Fin N):Prop:=
  ∃δ:ℝ,0<δ∧
    (∀i a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖)∧
    ∑i:Fin N,|1-‖upperTuple z j/lowerTuple z i‖^2|<(k:ℝ)*δ^2/2

theorem rowwise_radial_bound_quotient_distinct {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (L:∀i,lowerRadialNoCollision Y k z i)(H:∀j,upperRadialNoCollision Y k z j):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · intro i j eq
    by_contra ne
    obtain ⟨δ,dp,G,A⟩:=L i
    exact (not_le_of_gt A) (lower_collision_radial_burden U ny B z R Q ne eq dp G)
  · intro i j eq
    by_contra ne
    obtain ⟨δ,dp,G,A⟩:=H i
    exact (not_le_of_gt A) (upper_collision_radial_burden U ny B z R Q ne eq dp G)

def PureWeylRadialCertificateAtRank(N k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)→
    quotientRows k τ Y (coefficientMap z)=0→
    (quotientJacobian k τ Y (coefficientMap z)).det≠0→
      (∀i,lowerRadialNoCollision Y k z i)∧(∀j,upperRadialNoCollision Y k z j)

theorem pureWeyl_general_radial_certificate_sufficient {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (C:PureWeylRadialCertificateAtRank N k τ Y):
    pureWeylBoundaryExcludedAtRank N k τ Y:=by
  intro z R Q D
  obtain ⟨A,B'⟩:=C z R Q D
  exact rowwise_radial_bound_quotient_distinct U ny B z R Q A B'

#print axioms pureWeyl_general_radial_certificate_sufficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
