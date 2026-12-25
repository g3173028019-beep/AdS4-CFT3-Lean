import AdS4CFT3.TwistedABJMCharacteristicBethePolynomials
import Mathlib.Algebra.Polynomial.Roots
/-! # True microscopic equations directly in the symmetric characteristic data
The physical four-chiral products are scaled substitutions into the
opposite node's characteristic polynomial. On the superpotential
balance surface the lower numerator has no extra flavor factor;
the upper cleared polynomial has exactly one common (Y₀Y₁)^N.
The resulting two monic remainder maps depend only on the symmetric
characteristic coefficients, with no ordered-root gauge coordinates.
This is the suitable quotient chart for the Weyl-limit Jacobian. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {J:Type*}[Fintype J]

theorem scaled_linear_characteristic (z:J→ℂ)(a b:ℂ)(nb:b≠0):
    (∏i:J,(C a*X-C (b*z i)))=
      C (b^(Fintype.card J))*(characteristic z).comp (C (a/b)*X):=by
  have E(i:J):C a*X-C (b*z i)=C b*(C (a/b)*X-C (z i)):=by
    rw [mul_sub,←mul_assoc,←C_mul,←C_mul]
    rw [show b*(a/b)=a by field_simp]
  simp_rw [E]
  rw [prod_mul_distrib,prod_const,card_univ,←C_pow]
  congr 1
  unfold characteristic
  rw [Polynomial.prod_comp]
  simp

theorem characteristic_eval (z:J→ℂ)(w:ℂ):(characteristic z).eval w=∏i:J,(w-z i):=by
  simp [characteristic,Polynomial.eval_prod]

def symmetricLower(k N:ℕ)(Y:Flavors)(Q:ℂ[X]):ℂ[X]:=
  X^k*Q.comp (C ((Y 2)⁻¹)*X)*Q.comp (C ((Y 3)⁻¹)*X)-
    Q.comp (C (Y 0)*X)*Q.comp (C (Y 1)*X)

def symmetricUpper(k N:ℕ)(τ:ℂ)(Y:Flavors)(P:ℂ[X]):ℂ[X]:=
  C τ*X^k*P.comp (C (Y 2)*X)*P.comp (C (Y 3)*X)-
    P.comp (C ((Y 0)⁻¹)*X)*P.comp (C ((Y 1)⁻¹)*X)

theorem genuine_lower_characteristic_row(k:ℕ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(y:J→ℂ):
    lowerRowPolynomial k Y y=symmetricLower k (Fintype.card J) Y (characteristic y):=by
  let N:=Fintype.card J
  let Q:=characteristic y
  have T:(Y 0*Y 1)^N*(Y 2)^N*(Y 3)^N=1:=by
    rw [←mul_pow,←mul_pow]
    unfold balanced at B;rw [Fin.prod_univ_four] at B
    rw [B,one_pow]
  unfold lowerRowPolynomial symmetricLower
  rw [prod_mul_distrib,prod_mul_distrib]
  have A(a:ℂ)(nz:a≠0):(∏j:J,(X-C (a*y j)))=C (a^N)*Q.comp (C a⁻¹*X):=by
    simpa only [C_1,one_mul,one_div] using scaled_linear_characteristic y 1 a nz
  have D(a:ℂ):(∏j:J,(C a*X-C (y j)))=Q.comp (C a*X):=by
    simpa only [one_mul,one_pow,C_1,div_one] using scaled_linear_characteristic y a 1 one_ne_zero
  rw [A _ (ny 2),A _ (ny 3),D,D]
  change X^k*C ((Y 0*Y 1)^N)*((C (Y 2^N)*Q.comp _)*(C (Y 3^N)*Q.comp _))-_ = _
  have E:C ((Y 0*Y 1)^N)*C (Y 2^N)*C (Y 3^N)=1:=by rw [←C_mul,←C_mul,T,C_1]
  calc
    _=X^k*(C ((Y 0*Y 1)^N)*C (Y 2^N)*C (Y 3^N))*
        Q.comp (C ((Y 2)⁻¹)*X)*Q.comp (C ((Y 3)⁻¹)*X)-
        Q.comp (C (Y 0)*X)*Q.comp (C (Y 1)*X):=by ring
    _=_:=by rw [E,mul_one]

theorem genuine_upper_characteristic_row(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(x:J→ℂ):
    upperRowPolynomial k τ Y x=C ((Y 0*Y 1)^(Fintype.card J))*
      symmetricUpper k (Fintype.card J) τ Y (characteristic x):=by
  let N:=Fintype.card J
  let P:=characteristic x
  have A(a:ℂ):(∏i:J,(C (x i)-C a*X))=C ((-1:ℂ)^N)*P.comp (C a*X):=by
    have H:=scaled_linear_characteristic x (-a) (-1) (by norm_num)
    simp only [neg_mul,C_neg,C_1,neg_div_neg_eq,div_one] at H
    simpa only [neg_mul,neg_sub_neg,one_mul] using H
  have D(a:ℂ)(nz:a≠0):(∏i:J,(C (a*x i)-X))=C ((-a)^N)*P.comp (C a⁻¹*X):=by
    have H:=scaled_linear_characteristic x (-1) (-a) (neg_ne_zero.mpr nz)
    simp only [neg_mul,C_neg,C_1,neg_div_neg_eq,one_div,neg_mul,one_mul,neg_sub_neg] at H
    exact H
  unfold upperRowPolynomial symmetricUpper
  rw [prod_mul_distrib,prod_mul_distrib,A,A,D _ (ny 0),D _ (ny 1)]
  have E:C ((-1:ℂ)^N)*C ((-1:ℂ)^N)=1:=by rw [←C_mul,←mul_pow,show (-1:ℂ)*(-1)=1 by norm_num,one_pow,C_1]
  have F:C ((-Y 0)^N)*C ((-Y 1)^N)=C ((Y 0*Y 1)^N):=by rw [←C_mul,←mul_pow,neg_mul_neg]
  calc
    _=C ((Y 0*Y 1)^N)*C τ*X^k*(C ((-1:ℂ)^N)*C ((-1:ℂ)^N))*
        P.comp (C (Y 2)*X)*P.comp (C (Y 3)*X)-
        (C ((-Y 0)^N)*C ((-Y 1)^N))*P.comp (C ((Y 0)⁻¹)*X)*P.comp (C ((Y 1)⁻¹)*X):=by ring
    _=_:=by rw [E,F,mul_one];ring

theorem actual_symmetric_divisibility {k:ℕ}{τ:ℂ}{Y:Flavors}(nz:∀a,Y a≠0)(B:balanced Y)
    {x y:J→ℂ}(nx:Function.Injective x)(ny:Function.Injective y)
    (R:configurationRegular Y x y)(S:solutions k τ Y x y):
    characteristic x∣symmetricLower k (Fintype.card J) Y (characteristic y)∧
      characteristic y∣symmetricUpper k (Fintype.card J) τ Y (characteristic x):=by
  obtain ⟨L,U⟩:=true_original_vacuum_remainders nx ny R S
  have L':characteristic x∣lowerRowPolynomial k Y y:=
    (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic x)).mp L
  have U':characteristic y∣upperRowPolynomial k τ Y x:=
    (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic y)).mp U
  rw [genuine_lower_characteristic_row k nz B] at L'
  rw [genuine_upper_characteristic_row k τ nz] at U'
  refine ⟨L',?_⟩
  have unit:IsUnit (C ((Y 0*Y 1)^(Fintype.card J)):ℂ[X]):=
    (pow_ne_zero _ (mul_ne_zero (nz 0) (nz 1))).isUnit.map C
  exact unit.dvd_mul_left.mp U'

#print axioms actual_symmetric_divisibility
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
