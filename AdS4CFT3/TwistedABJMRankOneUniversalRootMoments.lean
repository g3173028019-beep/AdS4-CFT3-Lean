import AdS4CFT3.TwistedABJMRankOneUniversalExactLaurentWeight
/-! # Closed abelian universal genus-three index from genuine relative-root moments

For the full k-element nonzero relative ratio roots,
r^k=τ⁻¹, their integer moments are zero unless k divides
the winding, by actual multiplication by a primitive
k-th root of unity as a permutation. At winding k m the
moment is exactly k τ^(-m). Negative windings are included
without choosing a root label.

The prior Laurent extension has only windings −2,−1,0,1,2.
Hence for k>2 the complete original signed universal
genus-three abelian index is exactly
 −k⁶ [2+(Y₀+Y₁)(Y₂+Y₃)].
For k=2 the additional windings ±2 contribute
Y₀Y₁ τ + Y₂Y₃ τ⁻¹. This holds even where a ratio is a
matter-forbidden physical root, because its true Laurent
extension is zero; we did not insert nonzero singular
vacua into the localization sum. It is an exact rank-one
standard finite-index calculation, not a large-rank limit. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneFullRatioMoment(k:ℕ)(τ:ℂ)(m:ℤ):ℂ:=∑r:↥(nthRootsFinset k τ⁻¹),r.val^m

theorem rank_one_full_ratio_count(hk:0<k)(nt:τ≠0):(nthRootsFinset k τ⁻¹).card=k:=by
  have w:=Complex.isPrimitiveRoot_exp k hk.ne'
  rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero nt)),
    w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]

def fullRatioPrimitivePerm(hk:0<k){ω:ℂ}(W:IsPrimitiveRoot ω k):
    Equiv.Perm ↥(nthRootsFinset k τ⁻¹) where
  toFun r:=⟨ω*r.val,by
    rw [mem_nthRootsFinset hk,mul_pow,W.pow_eq_one,one_mul]
    exact (mem_nthRootsFinset hk _).mp r.property⟩
  invFun r:=⟨ω⁻¹*r.val,by
    rw [mem_nthRootsFinset hk,mul_pow,inv_pow,W.pow_eq_one,inv_one,one_mul]
    exact (mem_nthRootsFinset hk _).mp r.property⟩
  left_inv r:=Subtype.ext (by change ω⁻¹*(ω*r.val)=r.val;rw [←mul_assoc,inv_mul_cancel₀ (W.ne_zero hk.ne'),one_mul])
  right_inv r:=Subtype.ext (by change ω*(ω⁻¹*r.val)=r.val;rw [←mul_assoc,mul_inv_cancel₀ (W.ne_zero hk.ne'),one_mul])

theorem rank_one_full_ratio_moment_vanishes(hk:0<k)(m:ℤ)(D:¬(k:ℤ)∣m):
    rankOneFullRatioMoment k τ m=0:=by
  let ω:=Complex.exp (2*(Real.pi:ℂ)*I/k)
  have W:IsPrimitiveRoot ω k:=Complex.isPrimitiveRoot_exp k hk.ne'
  let e:Equiv.Perm ↥(nthRootsFinset k τ⁻¹):=fullRatioPrimitivePerm hk W
  have E:=Equiv.sum_comp e (fun r=>r.val^m)
  change (∑r:↥(nthRootsFinset k τ⁻¹),(ω*r.val)^m)=∑r:↥(nthRootsFinset k τ⁻¹),r.val^m at E
  simp_rw [mul_zpow,←mul_sum] at E
  change ω^m*rankOneFullRatioMoment k τ m=rankOneFullRatioMoment k τ m at E
  have ne:ω^m≠1:=fun H=>D ((W.zpow_eq_one_iff_dvd m).mp H)
  have H:(ω^m-1)*rankOneFullRatioMoment k τ m=0:=by linear_combination E
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr ne)

theorem rank_one_full_ratio_moment_divisible(hk:0<k)(nt:τ≠0)(m:ℤ):
    rankOneFullRatioMoment k τ ((k:ℤ)*m)=(k:ℂ)*τ^(-m):=by
  unfold rankOneFullRatioMoment
  have E(r:↥(nthRootsFinset k τ⁻¹)):r.val^((k:ℤ)*m)=τ^(-m):=by
    rw [zpow_mul,zpow_natCast,(mem_nthRootsFinset hk _).mp r.property,inv_zpow,zpow_neg]
  simp_rw [E,sum_const,card_univ,Fintype.card_coe,rank_one_full_ratio_count hk nt,nsmul_eq_mul]

theorem rank_one_full_ratio_moment_zero(hk:0<k)(nt:τ≠0):rankOneFullRatioMoment k τ 0=(k:ℂ):=by
  unfold rankOneFullRatioMoment
  simp only [zpow_zero,sum_const,card_univ,Fintype.card_coe,rank_one_full_ratio_count hk nt,nsmul_eq_mul,mul_one]

theorem rank_one_universal_index_via_laurent_moments(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 k τ ny B H=
      -(k:ℂ)^5*(Y 0*Y 1*rankOneFullRatioMoment k τ (-2)-
        (Y 0+Y 1+Y 0*Y 1*(Y 2+Y 3))*rankOneFullRatioMoment k τ (-1)+
        (2+(Y 0+Y 1)*(Y 2+Y 3))*(k:ℂ)-
        (Y 2+Y 3+(Y 0+Y 1)*Y 2*Y 3)*rankOneFullRatioMoment k τ 1+
        Y 2*Y 3*rankOneFullRatioMoment k τ 2):=by
  rw [rank_one_universal_index_laurent_all_ratios hk nt ny B L]
  congr 1
  have R(r:↥(nthRootsFinset k τ⁻¹)):r.val≠0:=by
    intro E
    have H: r.val^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp r.property
    rw [E,zero_pow hk.ne'] at H
    exact (inv_ne_zero nt) H.symm
  have E(r:↥(nthRootsFinset k τ⁻¹)):
      rankOneUniversalLaurentMatter Y r.val=
        Y 0*Y 1*r.val^(-2:ℤ)-
        (Y 0+Y 1+Y 0*Y 1*(Y 2+Y 3))*r.val^(-1:ℤ)+
        (2+(Y 0+Y 1)*(Y 2+Y 3))-
        (Y 2+Y 3+(Y 0+Y 1)*Y 2*Y 3)*r.val^(1:ℤ)+
        Y 2*Y 3*r.val^(2:ℤ):=by
    rw [zpow_one,show (r.val)^(2:ℤ)=(r.val)^2 by norm_num]
    exact rank_one_universal_laurent_expansion ny B (R r)
  simp_rw [E]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_coe,
    rank_one_full_ratio_count hk nt,nsmul_eq_mul]
  unfold rankOneFullRatioMoment
  ring

theorem rank_one_universal_index_large_level_exact(hk:2<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 k τ ny B H=
      -(k:ℂ)^6*(2+(Y 0+Y 1)*(Y 2+Y 3)):=by
  have kp:0<k:=by omega
  have d1:¬(k:ℤ)∣(1:ℤ):=by
    intro H
    have J: k∣1:=Int.natCast_dvd_natCast.mp H
    have K:=Nat.le_of_dvd (by decide:0<1) J
    omega
  have d2:¬(k:ℤ)∣(2:ℤ):=by
    intro H
    have J:k∣2:=Int.natCast_dvd_natCast.mp H
    have K:=Nat.le_of_dvd (by decide:0<2) J
    omega
  have n1:¬(k:ℤ)∣(-1:ℤ):=fun E=>d1 (dvd_neg.mp E)
  have n2:¬(k:ℤ)∣(-2:ℤ):=fun E=>d2 (dvd_neg.mp E)
  rw [rank_one_universal_index_via_laurent_moments kp nt ny B L,
    rank_one_full_ratio_moment_vanishes kp _ d1,rank_one_full_ratio_moment_vanishes kp _ d2,
    rank_one_full_ratio_moment_vanishes kp _ n1,rank_one_full_ratio_moment_vanishes kp _ n2]
  ring

theorem rank_one_universal_index_level_two_exact(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 2 τ ny B H=
      -(2:ℂ)^6*(2+(Y 0+Y 1)*(Y 2+Y 3)+Y 0*Y 1*τ+Y 2*Y 3*τ⁻¹):=by
  have kp:0<(2:ℕ):=by decide
  have d1:¬(2:ℤ)∣(1:ℤ):=by decide
  have n1:¬(2:ℤ)∣(-1:ℤ):=by decide
  have M:rankOneFullRatioMoment 2 τ 2=(2:ℂ)*τ⁻¹:=by
    simpa using rank_one_full_ratio_moment_divisible kp nt 1
  have N:rankOneFullRatioMoment 2 τ (-2)=(2:ℂ)*τ:=by
    simpa using rank_one_full_ratio_moment_divisible kp nt (-1)
  rw [rank_one_universal_index_via_laurent_moments kp nt ny B L,
    rank_one_full_ratio_moment_vanishes kp _ d1,rank_one_full_ratio_moment_vanishes kp _ n1,M,N]
  ring

#print axioms rank_one_full_ratio_moment_vanishes
#print axioms rank_one_universal_index_large_level_exact
#print axioms rank_one_universal_index_level_two_exact
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
