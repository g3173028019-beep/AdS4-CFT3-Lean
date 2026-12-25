import AdS4CFT3.TwistedABJMRankThreePureWeylClearedCertificate
import Mathlib.Algebra.MvPolynomial.Basic
/-! # Two rank-three pure-Weyl systems as explicit polynomial equations

The concrete lower/upper level-one cleared symmetric
candidate systems can be presented as six multivariate
polynomials in four variables: the three elementary
symmetric coordinates and an inverse of the actual
nonzero-divisor product. The other five equations are
the cleared repeated derivative, the cleared residual
singleton row, and all three coefficients of the monic
cubic remainder. The presentation is functorial over
commutative rings, so exact algebraic certificates can
be verified at rational Gaussian parameters without
discarding characteristic multiplicities or regularity.
Existence of a genuine candidate gives a common polynomial
zero; this is not a claim that these ideals are units. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset
variable {R S:Type*}[CommRing R][CommRing S]

def certLetter(s1 s2 s3 c t:R):R:=t^3-c*t^2*s1+c^2*t*s2-c^3*s3
def certCartan(s1 s2 s3 a:R):R:=a^3-a^2*s1+a*s2-s3
def certSlopeNumerator(s1 s2 s3 c:R):R:=c*s1-2*c^2*s2+3*c^3*s3

def certDerivative(s1 s2 s3 a b c d:R):R:=
  let P:=fun x=>certLetter s1 s2 s3 x 1
  let Q:=fun x=>certSlopeNumerator s1 s2 s3 x
  Q a*P b*P c*P d+Q b*P a*P c*P d-Q c*P a*P b*P d-Q d*P a*P b*P c-P a*P b*P c*P d

def certMatterNum (upper:Bool)(Y:Fin 4→R)(s1 s2 s3 t:R):R:=
  if upper then (Y 0*Y 1)^3*(certCartan s1 s2 s3 (Y 2*t)*certCartan s1 s2 s3 (Y 3*t))
  else (Y 0*Y 1)^3*(certLetter s1 s2 s3 (Y 2) t*certLetter s1 s2 s3 (Y 3) t)
def certMatterDen (upper:Bool)(Y:Fin 4→R)(s1 s2 s3 t:R):R:=
  if upper then certLetter s1 s2 s3 (Y 0) t*certLetter s1 s2 s3 (Y 1) t
  else certCartan s1 s2 s3 (Y 0*t)*certCartan s1 s2 s3 (Y 1*t)

def certNumPolynomial(upper:Bool)(Y:Fin 4→R)(t:R):R[X]:=
  if upper then (X-C (Y 2*t))*(X-C (Y 3*t))
  else (C t-C (Y 2)*X)*(C t-C (Y 3)*X)
def certDenPolynomial(upper:Bool)(Y:Fin 4→R)(t:R):R[X]:=
  if upper then (C (Y 0)*X-C t)*(C (Y 1)*X-C t)
  else (C (Y 0*t)-X)*(C (Y 1*t)-X)

def certReducedPolynomial(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):R[X]:=
  C ((Y 0*Y 1)^3*certMatterDen upper Y s1 s2 s3 1)*X*
    (certNumPolynomial upper Y 1)^2*certNumPolynomial upper Y s3-
      C (certMatterNum upper Y s1 s2 s3 1)*
      (certDenPolynomial upper Y 1)^2*certDenPolynomial upper Y s3
def certCubic(s1 s2 s3:R):R[X]:=X^3-C s1*X^2+C s2*X-C s3

theorem cert_cubic_monic [Nontrivial R](s1 s2 s3:R):(certCubic s1 s2 s3).Monic:=by
  unfold certCubic
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · compute_degree!
  · simp [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

def certSingularProduct(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):R:=
  s3*certMatterNum upper Y s1 s2 s3 1*certMatterDen upper Y s1 s2 s3 1*
    certMatterNum upper Y s1 s2 s3 s3*certMatterDen upper Y s1 s2 s3 s3

def pureWeylCertificateEquationValues(upper:Bool)(Y c:Fin 4→R)(s1 s2 s3 v:R):Fin 6→R:=
  let M:=certMatterNum upper Y s1 s2 s3
  let D:=certMatterDen upper Y s1 s2 s3
  let r:=certReducedPolynomial upper Y s1 s2 s3 %ₘ certCubic s1 s2 s3
  ![certDerivative s1 s2 s3 (c 0) (c 1) (c 2) (c 3),
    s3*M s3*D 1-M 1*D s3,
    r.coeff 0,r.coeff 1,r.coeff 2,
    v*certSingularProduct upper Y s1 s2 s3-1]

theorem cert_letter_map(φ:R→+*S)(s1 s2 s3 c t:R):
    φ (certLetter s1 s2 s3 c t)=certLetter (φ s1) (φ s2) (φ s3) (φ c) (φ t):=by
  simp [certLetter]
theorem cert_cartan_map(φ:R→+*S)(s1 s2 s3 a:R):
    φ (certCartan s1 s2 s3 a)=certCartan (φ s1) (φ s2) (φ s3) (φ a):=by
  simp [certCartan]
theorem cert_slope_num_map(φ:R→+*S)(s1 s2 s3 c:R):
    φ (certSlopeNumerator s1 s2 s3 c)=certSlopeNumerator (φ s1) (φ s2) (φ s3) (φ c):=by
  simp [certSlopeNumerator,map_ofNat]
theorem cert_derivative_map(φ:R→+*S)(s1 s2 s3 a b c d:R):
    φ (certDerivative s1 s2 s3 a b c d)=certDerivative (φ s1) (φ s2) (φ s3) (φ a) (φ b) (φ c) (φ d):=by
  simp [certDerivative,cert_letter_map,cert_slope_num_map]

theorem cert_matter_num_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 t:R):
    φ (certMatterNum upper Y s1 s2 s3 t)=certMatterNum upper (φ∘Y) (φ s1) (φ s2) (φ s3) (φ t):=by
  cases upper<;>simp [certMatterNum,cert_letter_map,cert_cartan_map,Function.comp_apply]
theorem cert_matter_den_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 t:R):
    φ (certMatterDen upper Y s1 s2 s3 t)=certMatterDen upper (φ∘Y) (φ s1) (φ s2) (φ s3) (φ t):=by
  cases upper<;>simp [certMatterDen,cert_letter_map,cert_cartan_map,Function.comp_apply]
theorem cert_num_polynomial_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(t:R):
    (certNumPolynomial upper Y t).map φ=certNumPolynomial upper (φ∘Y) (φ t):=by
  cases upper<;>simp [certNumPolynomial,Function.comp_apply]
theorem cert_den_polynomial_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(t:R):
    (certDenPolynomial upper Y t).map φ=certDenPolynomial upper (φ∘Y) (φ t):=by
  cases upper<;>simp [certDenPolynomial,Function.comp_apply]
theorem cert_reduced_polynomial_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):
    (certReducedPolynomial upper Y s1 s2 s3).map φ=
      certReducedPolynomial upper (φ∘Y) (φ s1) (φ s2) (φ s3):=by
  cases upper<;>simp [certReducedPolynomial,certMatterNum,certMatterDen,certLetter,certCartan,
    certNumPolynomial,certDenPolynomial,Function.comp_apply]
theorem cert_cubic_map(φ:R→+*S)(s1 s2 s3:R):
    (certCubic s1 s2 s3).map φ=certCubic (φ s1) (φ s2) (φ s3):=by
  simp [certCubic]
theorem cert_singular_product_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3:R):
    φ (certSingularProduct upper Y s1 s2 s3)=certSingularProduct upper (φ∘Y) (φ s1) (φ s2) (φ s3):=by
  simp [certSingularProduct,cert_matter_num_map,cert_matter_den_map]

theorem cert_equations_map [Nontrivial R](φ:R→+*S)(upper:Bool)(Y c:Fin 4→R)(s1 s2 s3 v:R)(i:Fin 6):
    φ (pureWeylCertificateEquationValues upper Y c s1 s2 s3 v i)=
      pureWeylCertificateEquationValues upper (φ∘Y) (φ∘c) (φ s1) (φ s2) (φ s3) (φ v) i:=by
  have F:(certReducedPolynomial upper Y s1 s2 s3%ₘcertCubic s1 s2 s3).map φ=
      certReducedPolynomial upper (φ∘Y) (φ s1) (φ s2) (φ s3)%ₘcertCubic (φ s1) (φ s2) (φ s3):=by
    rw [map_modByMonic φ (cert_cubic_monic s1 s2 s3),cert_reduced_polynomial_map,cert_cubic_map]
  fin_cases i <;>simp [pureWeylCertificateEquationValues,Function.comp_apply,cert_derivative_map,cert_matter_num_map,
    cert_matter_den_map,←coeff_map,F,cert_singular_product_map]

abbrev PureWeylCertificatePolynomial:=MvPolynomial (Fin 4) ℂ

def pureWeylLetterCoefficients (upper:Bool)(Y:Flavors):Fin 4→ℂ:=
  if upper then ![Y 0,Y 1,(Y 2)⁻¹,(Y 3)⁻¹] else ![(Y 0)⁻¹,(Y 1)⁻¹,Y 2,Y 3]

def rankThreePureWeylCertificatePolynomials(upper:Bool)(Y:Flavors):Fin 6→PureWeylCertificatePolynomial:=
  pureWeylCertificateEquationValues upper (MvPolynomial.C∘Y) (MvPolynomial.C∘pureWeylLetterCoefficients upper Y)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

theorem rank_three_certificate_eval(upper:Bool)(Y:Flavors)(v:Fin 4→ℂ)(j:Fin 6):
    (MvPolynomial.eval v) (rankThreePureWeylCertificatePolynomials upper Y j)=
      pureWeylCertificateEquationValues upper Y (pureWeylLetterCoefficients upper Y) (v 0) (v 1) (v 2) (v 3) j:=by
  unfold rankThreePureWeylCertificatePolynomials
  rw [cert_equations_map]
  simp [Function.comp_def]

#print axioms rank_three_certificate_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
