import AdS4CFT3.TwistedABJMPrincipalSingleRadiusOccupationBound
import AdS4CFT3.TwistedABJMPhysicalMatterRadialReflection
/-! Exact monic polynomials for an original matter row at a fixed
radial circle. Each off-ring opposite color contributes two monic
quadratics before and after radial conjugation. Their crossed product
has degree four, not a clearing-denominator bound from all N colors. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

/-- true means the variable is on the lower node. -/
def actualRingNumerator (lo:Bool)(Y:Flavors)(w:ℂ):ℂ[X]:=
  if lo then (X-C (Y 2*w))*(X-C (Y 3*w)) else (X-C (w/Y 2))*(X-C (w/Y 3))
def actualRingDenominator (lo:Bool)(Y:Flavors)(w:ℂ):ℂ[X]:=
  if lo then (X-C (w/Y 0))*(X-C (w/Y 1)) else (X-C (Y 0*w))*(X-C (Y 1*w))
def actualRingReflectedPartner (ρ:ℝ)(w:ℂ):ℂ:=(ρ:ℂ)^2/(conj w)
def actualOffRing (w:J→ℂ)(ρ:ℝ):Finset J:=univ.filter (fun j=>‖w j‖≠ρ)
def actualOffRingA(lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):ℂ[X]:=
    actualRingNumerator lo Y w*actualRingDenominator lo Y (actualRingReflectedPartner ρ w)
def actualOffRingB(lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):ℂ[X]:=
    actualRingNumerator lo Y (actualRingReflectedPartner ρ w)*actualRingDenominator lo Y w

def actualOffRingPolynomial(lo:Bool)(Y:Flavors)(ρ:ℝ)(w:J→ℂ)(k:ℕ)(c:ℂ):ℂ[X]:=
    X^(2*k)*(∏j∈actualOffRing w ρ,actualOffRingA lo Y ρ (w j))-
    C c*(∏j∈actualOffRing w ρ,actualOffRingB lo Y ρ (w j))

lemma actual_ring_numerator_monic (lo:Bool)(Y:Flavors)(w:ℂ):(actualRingNumerator lo Y w).Monic:=by
  cases lo <;> exact (monic_X_sub_C _).mul (monic_X_sub_C _)
lemma actual_ring_denominator_monic (lo:Bool)(Y:Flavors)(w:ℂ):(actualRingDenominator lo Y w).Monic:=by
  cases lo <;> exact (monic_X_sub_C _).mul (monic_X_sub_C _)
lemma actual_ring_two_linear_degree (a b:ℂ):((X-C a)*(X-C b)).natDegree=2:=by
  rw [Monic.natDegree_mul (monic_X_sub_C a) (monic_X_sub_C b),natDegree_X_sub_C,natDegree_X_sub_C]

lemma actual_ring_numerator_degree (lo:Bool)(Y:Flavors)(w:ℂ):(actualRingNumerator lo Y w).natDegree=2:=by
  cases lo <;> exact actual_ring_two_linear_degree _ _
lemma actual_ring_denominator_degree (lo:Bool)(Y:Flavors)(w:ℂ):(actualRingDenominator lo Y w).natDegree=2:=by
  cases lo <;> exact actual_ring_two_linear_degree _ _
lemma actual_off_ring_A_monic (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):(actualOffRingA lo Y ρ w).Monic:=
  (actual_ring_numerator_monic _ _ _).mul (actual_ring_denominator_monic _ _ _)
lemma actual_off_ring_B_monic (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):(actualOffRingB lo Y ρ w).Monic:=
  (actual_ring_numerator_monic _ _ _).mul (actual_ring_denominator_monic _ _ _)
lemma actual_off_ring_A_degree (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):(actualOffRingA lo Y ρ w).natDegree=4:=by
  unfold actualOffRingA
  rw [Monic.natDegree_mul (actual_ring_numerator_monic _ _ _) (actual_ring_denominator_monic _ _ _),actual_ring_numerator_degree,actual_ring_denominator_degree]
lemma actual_off_ring_B_degree (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:ℂ):(actualOffRingB lo Y ρ w).natDegree=4:=by
  unfold actualOffRingB
  rw [Monic.natDegree_mul (actual_ring_numerator_monic _ _ _) (actual_ring_denominator_monic _ _ _),actual_ring_numerator_degree,actual_ring_denominator_degree]

theorem actual_off_ring_polynomial_degree (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:J→ℂ){k:ℕ}(hk:0<k)(c:ℂ):
    (actualOffRingPolynomial lo Y ρ w k c).natDegree=2*k+4*(actualOffRing w ρ).card:=by
  let s:=actualOffRing w ρ
  let A:=∏j∈s,actualOffRingA lo Y ρ (w j)
  let B:=∏j∈s,actualOffRingB lo Y ρ (w j)
  have M:A.Monic:=monic_prod_of_monic _ _ fun _ _=>actual_off_ring_A_monic _ _ _ _
  have dA:A.natDegree=4*s.card:=by
    unfold A;rw [natDegree_prod_of_monic s _ (fun _ _=>actual_off_ring_A_monic _ _ _ _)];simp [actual_off_ring_A_degree,Nat.mul_comm]
  have dB:B.natDegree=4*s.card:=by
    unfold B;rw [natDegree_prod_of_monic s _ (fun _ _=>actual_off_ring_B_monic _ _ _ _)];simp [actual_off_ring_B_degree,Nat.mul_comm]
  have E:((X:ℂ[X])^(2*k)*A).natDegree=2*k+4*s.card:=by
    rw [Monic.natDegree_mul (monic_X_pow _) M,natDegree_X_pow,dA]
  have F:(C c*B).natDegree≤4*s.card:=(natDegree_C_mul_le _ _).trans_eq dB
  change ((X:ℂ[X])^(2*k)*A-C c*B).natDegree=_
  rw [natDegree_sub_eq_left_of_natDegree_lt (F.trans_lt (by rw [E];omega)),E]

theorem actual_off_ring_polynomial_nonzero (lo:Bool)(Y:Flavors)(ρ:ℝ)(w:J→ℂ){k:ℕ}(hk:0<k)(c:ℂ):
    actualOffRingPolynomial lo Y ρ w k c≠0:=by
  intro E
  have D:=actual_off_ring_polynomial_degree lo Y ρ w hk c
  rw [E,natDegree_zero] at D;omega

#print axioms actual_off_ring_polynomial_degree
#print axioms actual_off_ring_polynomial_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
