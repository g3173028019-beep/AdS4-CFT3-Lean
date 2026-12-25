import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
import AdS4CFT3.TwistedABJMActualUniversalRootHandleBridge
/-! # Exact rank-one genus-three weight extended by zero at chiral poles

At the actual universal genus-three twist n_a=−1,
the four Ramond factors occur with inverse powers.
The true half-lift product is −1, so the abelian weight
reduces exactly to
   −k⁴ (1−Y₀/r)(1−Y₁/r)(1−Y₂ r)(1−Y₃ r).
The formula remains a finite Laurent polynomial at every
nonzero relative root, including actual forbidden matter
ratios, where it is identically zero. Thus the exact
physical complete sum over REGULAR roots is equal to the
sum of this *polynomial extension* over all roots
r^k=τ⁻¹. No singular vacuum is inserted as a nonzero
term, and arbitrary magnetic exponents need not have
this extension. This is the finite abelian universal
handle, not a selected nonabelian saddle extrapolation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {Y H:Flavors}{τ:ℂ}{k:ℕ}

def rankOneUniversalLaurentMatter(Y:Flavors)(r:ℂ):ℂ:=
  (1-Y 0/r)*(1-Y 1/r)*(1-Y 2*r)*(1-Y 3*r)

theorem rank_one_universal_laurent_matter_vanishes(ny:∀a,Y a≠0){r:ℂ}(nr:r≠0)(R:¬regular Y r):
    rankOneUniversalLaurentMatter Y r=0:=by
  unfold regular numerator denominator at R
  have E:(1-Y 2*r)*(1-Y 3*r)=0∨(Y 0-r)*(Y 1-r)=0:=by
    by_contra! H;exact R ⟨H.1,H.2⟩
  unfold rankOneUniversalLaurentMatter
  obtain A|A:=E
  · rw [show (1-Y 0/r)*(1-Y 1/r)*(1-Y 2*r)*(1-Y 3*r)=
      ((1-Y 0/r)*(1-Y 1/r))*((1-Y 2*r)*(1-Y 3*r)) by ring,A,mul_zero]
  · have H0:1-Y 0/r= -(Y 0-r)/r:=by field_simp [nr];ring
    have H1:1-Y 1/r= -(Y 1-r)/r:=by field_simp [nr];ring
    rw [H0,H1,div_mul_div_comm,neg_mul_neg,A,zero_div,zero_mul,zero_mul]

theorem rank_one_universal_laurent_weight_exact(L:PhysicalHalfLift Y H){r:ℂ}(nr:r≠0):
    rankOneRatioOrbitalWeight 3 universalThreePhysicalFlux k H r=
      -(k:ℂ)^4*rankOneUniversalLaurentMatter Y r:=by
  let s:=rankOneRatioSquareRoot r
  have Q:s^2=r:=rank_one_ratio_square_root_square r
  have E:=lifted_pair_inverse_product (p:=1) (q:=s) L (x:=1) (y:=r) (by norm_num) Q one_ne_zero nr
  unfold rankOneRatioOrbitalWeight universalThreePhysicalFlux
  change ((k:ℂ)^2)^(2:ℤ)*(∏a:Fin 4,(liftedRamond H 1 s a)^(-1:ℤ))=_
  rw [show ((k:ℂ)^2)^(2:ℤ)=(k:ℂ)^4 by norm_num;ring,show
    (∏a:Fin 4,(liftedRamond H 1 s a)^(-1:ℤ))=(∏a:Fin 4,(liftedRamond H 1 s a)⁻¹) by simp,E]
  unfold fourChirals rankOneUniversalLaurentMatter
  simp only [mul_one,one_mul]
  field_simp [nr] <;>ring

theorem rank_one_universal_index_laurent_all_ratios(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H):
    originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 k τ ny B H=
      -(k:ℂ)^5*∑r:↥(nthRootsFinset k τ⁻¹),rankOneUniversalLaurentMatter Y r.val:=by
  rw [rank_one_complete_original_index_ratio_sum hk nt ny B]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      rankOneRatioOrbitalWeight 3 universalThreePhysicalFlux k H r.val=-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val:=by
    have C:=((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).2
    have nr:r.val≠0:=by intro H;rw [H,zero_pow hk.ne',mul_zero] at C;exact zero_ne_one C
    exact rank_one_universal_laurent_weight_exact L nr
  simp_rw [E,←mul_sum,←mul_assoc]
  have F: (k:ℂ)*(-(k:ℂ)^4)= -(k:ℂ)^5:=by ring
  rw [F]
  congr 1
  let S:=nthRootsFinset k τ⁻¹
  have S0:rankOneRegularRatioFinset k τ Y=S.filter (regular Y):=rfl
  rw [S0,Finset.sum_coe_sort (S.filter (regular Y)) (rankOneUniversalLaurentMatter Y),
    Finset.sum_coe_sort S (rankOneUniversalLaurentMatter Y)]
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro r R
  by_cases reg:regular Y r
  · simp [reg]
  · have nr:r≠0:=by
      intro E
      have T: r^k=τ⁻¹:=(mem_nthRootsFinset hk τ⁻¹).mp R
      rw [E,zero_pow hk.ne'] at T
      exact (inv_ne_zero nt) T.symm
    simp [reg,rank_one_universal_laurent_matter_vanishes ny nr reg]

theorem rank_one_universal_laurent_expansion(ny:∀a,Y a≠0)(B:balanced Y){r:ℂ}(nr:r≠0):
    rankOneUniversalLaurentMatter Y r=
      Y 0*Y 1*r^(-2:ℤ)-
      (Y 0+Y 1+Y 0*Y 1*(Y 2+Y 3))*r^(-1:ℤ)+
      (2+(Y 0+Y 1)*(Y 2+Y 3))-
      (Y 2+Y 3+(Y 0+Y 1)*Y 2*Y 3)*r+
      Y 2*Y 3*r^2:=by
  have E:=B
  rw [balanced,Fin.prod_univ_four] at E
  unfold rankOneUniversalLaurentMatter
  rw [show (r:ℂ)^(-2:ℤ)=(r^2)⁻¹ by norm_num,
    show (r:ℂ)^(-1:ℤ)=r⁻¹ by norm_num]
  field_simp [nr]
  linear_combination r^2*E

#print axioms rank_one_universal_laurent_weight_exact
#print axioms rank_one_universal_index_laurent_all_ratios
#print axioms rank_one_universal_laurent_expansion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
