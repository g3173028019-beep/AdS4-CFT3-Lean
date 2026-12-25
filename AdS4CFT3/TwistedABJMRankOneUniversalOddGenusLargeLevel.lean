import AdS4CFT3.TwistedABJMRankOneUniversalOddGenusLaurent
/-! # Exact all-odd-universal-genus large-level abelian finite formula

Let g=2p+1 with p>0, and form the actual two original
doublet polynomials L(X)=(1−Y₀ X)(1−Y₁ X),
U(X)=(1−Y₂ X)(1−Y₃ X). The Laurent weight factor is
L(r⁻¹)^p U(r)^p. Both degree bounds are 2p, so the actual
complete relative-root sum is determined by integer
moments b−a with |b−a|≤2p. When k>2p, the exact primitive
root permutation kills all off-diagonal coefficient pairs;
only a=b survive. Thus the full original universal odd
genus rank-one signed index equals
 k² (−k⁴)^p Σ_{a=0}^{2p} coeff(L^p,a) coeff(U^p,a)
and is independent of the nonzero τ. No approximate
large-level limit is used; this is an exact finite-level
formula above the indicated threshold. Chiral singular
relative roots contribute the proven zero extension. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneLowerMatterPolynomial(Y:Flavors):ℂ[X]:=(1-C (Y 0)*X)*(1-C (Y 1)*X)
def rankOneUpperMatterPolynomial(Y:Flavors):ℂ[X]:=(1-C (Y 2)*X)*(1-C (Y 3)*X)

theorem rank_one_linear_matter_degree_le(c:ℂ):(1-C c*X).natDegree≤1:=by
  calc
    _≤max (natDegree (1:ℂ[X])) (natDegree (C c*X)):=natDegree_sub_le _ _
    _≤1:=by
      simp only [natDegree_one,zero_le, max_le_iff,true_and]
      calc
        _≤(C c).natDegree+X.natDegree:=natDegree_mul_le
        _≤1:=by simp

theorem rank_one_doublet_polynomial_degree_le(c d:ℂ):
    ((1-C c*X)*(1-C d*X)).natDegree≤2:=by
  exact (natDegree_mul_le.trans (Nat.add_le_add (rank_one_linear_matter_degree_le c) (rank_one_linear_matter_degree_le d)))

theorem rank_one_lower_polynomial_power_degree(Y:Flavors)(p:ℕ):
    (rankOneLowerMatterPolynomial Y^p).natDegree≤2*p:=by
  calc
    _≤p*(rankOneLowerMatterPolynomial Y).natDegree:=natDegree_pow_le
    _≤p*2:=Nat.mul_le_mul_left _ (rank_one_doublet_polynomial_degree_le _ _)
    _=_:=Nat.mul_comm _ _

theorem rank_one_upper_polynomial_power_degree(Y:Flavors)(p:ℕ):
    (rankOneUpperMatterPolynomial Y^p).natDegree≤2*p:=by
  calc
    _≤p*(rankOneUpperMatterPolynomial Y).natDegree:=natDegree_pow_le
    _≤p*2:=Nat.mul_le_mul_left _ (rank_one_doublet_polynomial_degree_le _ _)
    _=_:=Nat.mul_comm _ _

theorem rank_one_universal_laurent_polynomial_pair(Y:Flavors)(r:ℂ)(p:ℕ):
    (rankOneUniversalLaurentMatter Y r)^p=
      (rankOneLowerMatterPolynomial Y^p).eval r⁻¹*(rankOneUpperMatterPolynomial Y^p).eval r:=by
  simp only [rankOneLowerMatterPolynomial,rankOneUpperMatterPolynomial,eval_pow,eval_mul,eval_sub,eval_one,eval_C,eval_X]
  unfold rankOneUniversalLaurentMatter
  simp only [div_eq_mul_inv,mul_pow]
  ring

theorem rank_one_universal_laurent_power_expansion(Y:Flavors){r:ℂ}(nr:r≠0)(p:ℕ):
    (rankOneUniversalLaurentMatter Y r)^p=
      ∑a∈range (2*p+1),∑b∈range (2*p+1),
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        r^((b:ℤ)-(a:ℤ)):=by
  rw [rank_one_universal_laurent_polynomial_pair]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (rank_one_lower_polynomial_power_degree Y p)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (rank_one_upper_polynomial_power_degree Y p))]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  have E:(r⁻¹)^a*r^b=r^((b:ℤ)-(a:ℤ)):=by
    rw [inv_pow,zpow_sub₀ nr,zpow_natCast,zpow_natCast,div_eq_mul_inv,mul_comm]
  calc
    _=((rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b)*((r⁻¹)^a*r^b):=by ring
    _=_:=by rw [E]

theorem rank_one_universal_odd_index_double_moment_formula(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (L:PhysicalHalfLift Y H){p:ℕ}(hp:0<p):
    originalActiveAllGenusIndex (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p) 1 k τ ny B H=
      (k:ℂ)*(-(k:ℂ)^4)^p*
      (∑a∈range (2*p+1),∑b∈range (2*p+1),
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ))):=by
  rw [rank_one_universal_odd_full_index_all_ratios hk nt ny B L hp]
  simp_rw [mul_pow,←mul_sum,←mul_assoc]
  congr 1
  have R(r:↥(nthRootsFinset k τ⁻¹)):r.val≠0:=by
    intro E
    have J:r.val^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp r.property
    rw [E,zero_pow hk.ne'] at J
    exact (inv_ne_zero nt) J.symm
  simp_rw [fun r:↥(nthRootsFinset k τ⁻¹)=>rank_one_universal_laurent_power_expansion Y (R r) p]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←mul_sum]
  rfl

theorem rank_one_universal_odd_index_large_level_exact
    {p:ℕ}(hp:0<p)(hk:2*p<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    originalActiveAllGenusIndex (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p) 1 k τ ny B H=
      (k:ℂ)^2*(-(k:ℂ)^4)^p*
      (∑a∈range (2*p+1),(rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff a):=by
  have kp:0<k:=by omega
  rw [rank_one_universal_odd_index_double_moment_formula kp nt ny B L hp]
  have D(a b:ℕ)(ha:a∈range (2*p+1))(hb:b∈range (2*p+1))(E:a≠b):
      ¬(k:ℤ)∣((b:ℤ)-(a:ℤ)):=by
    intro H
    have ne:(b:ℤ)-(a:ℤ)≠0:=by omega
    have Q:=Int.natAbs_le_of_dvd_ne_zero H ne
    rw [Int.natAbs_natCast] at Q
    have ha':a<2*p+1:=mem_range.mp ha
    have hb':b<2*p+1:=mem_range.mp hb
    omega
  have F(a:ℕ)(ha:a∈range (2*p+1)):
      (∑b∈range (2*p+1),(rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)))=
      (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff a*(k:ℂ):=by
    rw [sum_eq_single a]
    · rw [sub_self,rank_one_full_ratio_moment_zero kp nt]
    · intro b hb E
      rw [rank_one_full_ratio_moment_vanishes kp _ (D a b ha hb E.symm),mul_zero]
    · exact fun H=>(H ha).elim
  have E:(∑a∈range (2*p+1),∑b∈range (2*p+1),
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)))=
      (∑a∈range (2*p+1),(rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff a)*(k:ℂ):=by
    rw [sum_mul]
    exact sum_congr rfl F
  rw [E]
  ring

#print axioms rank_one_universal_laurent_power_expansion
#print axioms rank_one_universal_odd_index_double_moment_formula
#print axioms rank_one_universal_odd_index_large_level_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
