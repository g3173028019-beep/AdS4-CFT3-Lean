import AdS4CFT3.TwistedABJMRankThreeTwoRemainderZeroEquivalence
import AdS4CFT3.TwistedABJMQuotientDeterminantPolynomial
/-! # Actual rank-three coefficient reconstruction from the four saturated variables

The normalized pure-Weyl equations use s1,s2,s3 and the
reciprocal v of the entire true physical nonzero-factor
product. At level and relative topological fugacity one,
the common complex scale a=D/M is already polynomial
in these four variables:
    a = v s3 D₁² M₂ D₂.
This follows from the actual saturation equation
v s3 M₁ D₁ M₂ D₂=1, not a new rational assumption.

The repeated-node cubic has roots (a,a,a s3).
The opposite polynomial is the monic symmetric cubic
with its elementary coordinates scaled by a,a²,a³.
The actual six original characteristic coefficients
are therefore literal polynomials in the four
normalized variables, even at simultaneous Weyl
degeneracies. This opens the route to supplementing
the existing exact seven equations by one additional
nonzero-Qdet saturation, without reverting to six
independent characteristic coefficients. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset
variable {R S:Type*}[CommRing R][CommRing S]

def rankThreeScaledSymmetricCoefficients(a s1 s2 s3:R):Fin 3→R:=![-a^3*s3,a^2*s2,-a*s1]
def rankThreeScaledRepeatedCoefficients(a t:R):Fin 3→R:=![-a^3*t,a^2*(1+2*t),-a*(2+t)]

def normalizedCertificateScale(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R):R:=
  v*s3*(certMatterDen upper Y s1 s2 s3 1)^2*
    certMatterNum upper Y s1 s2 s3 s3*certMatterDen upper Y s1 s2 s3 s3

def normalizedCertificateCoefficients(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R):CoeffIndex 3→R:=
  let a:=normalizedCertificateScale upper Y s1 s2 s3 v
  let P:=rankThreeScaledRepeatedCoefficients a s3
  let Q:=rankThreeScaledSymmetricCoefficients a s1 s2 s3
  if upper then joinTuples Q P else joinTuples P Q

theorem normalized_certificate_scale_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R):
    φ (normalizedCertificateScale upper Y s1 s2 s3 v)=
      normalizedCertificateScale upper (φ∘Y) (φ s1) (φ s2) (φ s3) (φ v):=by
  simp [normalizedCertificateScale,cert_matter_num_map,cert_matter_den_map]

theorem normalized_certificate_coefficients_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(s1 s2 s3 v:R)
    (i:CoeffIndex 3):
    φ (normalizedCertificateCoefficients upper Y s1 s2 s3 v i)=
      normalizedCertificateCoefficients upper (φ∘Y) (φ s1) (φ s2) (φ s3) (φ v) i:=by
  cases upper <;> cases i <;> rename_i i <;> fin_cases i <;>
    simp [normalizedCertificateCoefficients,joinTuples,rankThreeScaledRepeatedCoefficients,
      rankThreeScaledSymmetricCoefficients,normalized_certificate_scale_map,map_ofNat]

theorem normalized_certificate_scale_is_ratio(upper:Bool)(Y:Flavors)(s1 s2 s3 v:ℂ)
    (V:v*certSingularProduct upper Y s1 s2 s3=1):
    normalizedCertificateScale upper Y s1 s2 s3 v=
      certMatterDen upper Y s1 s2 s3 1/certMatterNum upper Y s1 s2 s3 1:=by
  have F:certSingularProduct upper Y s1 s2 s3≠0:=by intro E;rw [E,mul_zero] at V;exact zero_ne_one V
  have FF:=(cert_singular_product_nonzero_iff upper Y s1 s2 s3).mp F
  have M:certMatterNum upper Y s1 s2 s3 1≠0:=FF.2.1
  apply (eq_div_iff M).mpr
  calc
    _=certMatterDen upper Y s1 s2 s3 1*(v*certSingularProduct upper Y s1 s2 s3):=by
      unfold normalizedCertificateScale certSingularProduct
      ring
    _=_:=by rw [V,mul_one]

theorem rank_three_scaled_moments (a:ℂ)(r:Fin 3→ℂ):
    ratioSymmOne (fun i=>a*r i)=a*ratioSymmOne r∧
      ratioSymmTwo (fun i=>a*r i)=a^2*ratioSymmTwo r∧
      ratioSymmThree (fun i=>a*r i)=a^3*ratioSymmThree r:=by
  unfold ratioSymmOne ratioSymmTwo ratioSymmThree
  constructor
  · ring
  · constructor <;> ring

theorem rank_three_cubic_lowerCoefficients(s1 s2 s3:ℂ):
    lowerCoefficients (N:=3) (rankThreeSymmetricCubic s1 s2 s3)=![-s3,s2,-s1]:=by
  funext i
  fin_cases i <;> simp [lowerCoefficients,rankThreeSymmetricCubic,coeff_C_mul,coeff_X_pow]

theorem rank_three_scaled_characteristic_coefficients(a:ℂ)(r:Fin 3→ℂ):
    lowerCoefficients (N:=3) (characteristic (fun i=>a*r i))=
      rankThreeScaledSymmetricCoefficients a (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  rw [rank_three_characteristic_symmetric_cubic]
  obtain ⟨A,B,C⟩:=rank_three_scaled_moments a r
  rw [A,B,C,rank_three_cubic_lowerCoefficients]
  simp [rankThreeScaledSymmetricCoefficients,neg_mul]

theorem rank_three_repeated_characteristic_coefficients {x:Fin 3→ℂ}{i j h:Fin 3}(ne:i≠j)
    (E:(univ\{i,j}:Finset (Fin 3))={h}){a t:ℂ}(I:x i=a)(J:x j=a)(H:x h=a*t):
    lowerCoefficients (N:=3) (characteristic x)=rankThreeScaledRepeatedCoefficients a t:=by
  have F:characteristic x=rankThreeSymmetricCubic (a*(2+t)) (a^2*(1+2*t)) (a^3*t):=by
    unfold characteristic rankThreeSymmetricCubic
    calc
      _=(∏u∈(univ\{i,j}:Finset (Fin 3)),(X-C (x u)))*(∏u∈({i,j}:Finset (Fin 3)),(X-C (x u))):=
        (prod_sdiff (subset_univ ({i,j}:Finset (Fin 3)))).symm
      _=_:=by
        rw [E,prod_singleton,prod_pair ne,I,J,H]
        simp only [map_mul,map_add,map_pow,map_ofNat,map_one]
        ring
  rw [F,rank_three_cubic_lowerCoefficients]
  simp [rankThreeScaledRepeatedCoefficients,neg_mul]

theorem rank_three_repeated_tuple_coefficients(a t:ℂ):
    lowerCoefficients (N:=3) (characteristic (fun i=>a*repeatedNormalizedTuple t i))=
      rankThreeScaledRepeatedCoefficients a t:=by
  apply rank_three_repeated_characteristic_coefficients (i:=0) (j:=1) (h:=2)
  · decide
  · decide
  · simp [repeatedNormalizedTuple]
  · simp [repeatedNormalizedTuple]
  · rfl

#print axioms normalized_certificate_scale_is_ratio
#print axioms rank_three_scaled_characteristic_coefficients
#print axioms rank_three_repeated_characteristic_coefficients
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
