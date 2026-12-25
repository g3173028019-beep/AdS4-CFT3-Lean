import AdS4CFT3.TwistedFlavorRamondFlux
/-! # Exact physical background-flux ratio at every rank
The signed (+1,+1,-1,-1) background shift is opposite the gauge-flux
insertion on each matter determinant. The *actual* Bethe equations
convert its product into a single Chern–Simons holonomy product. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Set Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open AdS4CFT3.TwistedCircleProduct AdS4CFT3.TwistedChiralFactor AdS4CFT3.TwistedABJMMatter
def bgShift (n:Fin 4→ℤ)(m:ℤ):Fin 4→ℤ:=![n 0+m,n 1+m,n 2-m,n 3-m]
theorem bgShift_total (n:Fin 4→ℤ)(m:ℤ):∑i,bgShift n m i=∑i,n i:=by simp [bgShift,Fin.sum_univ_four];ring
theorem chiral_shift {u:ℂ}(h:AdS4CFT3.TwistedCircleProduct.regular u)(d n m:ℤ):
    factor d (n+m) u=(weight u)^(-m)*factor d n u:=by
  unfold factor;rw [show exponent d (n+m)= -m+exponent d n by unfold exponent;ring,zpow_add₀ (off_poles h)]
theorem single_bg_shift {A:Fin 4→ℂ}{v:ℂ}(h:Reg A v)(n:Fin 4→ℤ)(d m:ℤ):
    matter d (bgShift n m) A v=(insertion A v)^(-m)*matter d n A v:=by
  change factor d (n 0+m) (v+A 0)*factor d (n 1+m) (v+A 1)*factor (-d) (n 2-m) (-v+A 2)*factor (-d) (n 3-m) (-v+A 3)=_
  unfold matter
  rw [show n 2-m=n 2+(-m) by ring,show n 3-m=n 3+(-m) by ring,
    chiral_shift h.1,chiral_shift h.2.1,chiral_shift h.2.2.1,chiral_shift h.2.2.2]
  unfold insertion;rw [div_zpow,mul_zpow,mul_zpow,neg_neg]
  simp only [zpow_neg,div_eq_mul_inv,mul_inv,inv_inv];ring
def gaugeDif {N:ℕ}(z:Point N)(i j:Fin N):ℂ:=gaugeU z (low i)-gaugeU z (high j)
theorem inv_fug_gauge {N:ℕ}(z:Point N)(i j:Fin N):(fugacity (gaugeDif z i j))⁻¹=hol z (high j)/hol z (low i):=by
  have eq:fugacity (gaugeDif z i j)=hol z (low i)/hol z (high j):=by
    unfold fugacity gaugeDif gaugeU hol
    rw [←Complex.exp_sub];congr 1
    calc
      I*(-I*z (low i)- -I*z (high j))= -(I^2)*z (low i)+(I^2)*z (high j):=by ring
      _=_:=by rw [Complex.I_sq];ring
  rw [eq,inv_div]
def chirals {N:ℕ}(F:Fin 4→ℝ)(q:Fin N→Fin N→ℤ)(n:Fin 4→ℤ)(z:Point N):ℂ:=
  ∏i,∏j,matter (q i j) n (liftΔ F) (gaugeDif z i j)
def csFlux {N:ℕ}(k:ℕ)(z:Point N):ℂ:=(-1:ℂ)^(N^2)*∏i,(hol z (low i))^k
theorem exact_flux {N k:ℕ}{F:Fin 4→ℝ}(total:∑i,F i=2*Real.pi){z:Point N}(R:regularFour (physicalY F) (hol z))
    (sol:∀u,fourRows k 1 (physicalY F) (hol z) u=1)(q:Fin N→Fin N→ℤ)(n:Fin 4→ℤ)(m:ℤ):
    chirals F q (bgShift n m) z=(csFlux k z)^m*chirals F q n z:=by
  let A:=liftΔ F;let Y:=physicalY F;let I':=fun i j=>insertion A (gaugeDif z i j)
  let sc:=fun i j=>Abelian.scattering Y (hol z (high j)/hol z (low i))
  have rr(i j:Fin N):Abelian.reg Y (fugacity (gaugeDif z i j))⁻¹:=by rw [inv_fug_gauge];exact R i j
  have regular(i j:Fin N):Reg A (gaugeDif z i j):=matter_regular (rr i j)
  have sign(i j:Fin N):I' i j= -sc i j:=by have eq:=ramond_scatter total (rr i j);rw [inv_fug_gauge] at eq;exact eq
  have row(i:Fin N):(∏j,I' i j)⁻¹=(-1:ℂ)^N*(hol z (low i))^k:=by
    have r:(hol z (low i))^k*(∏j,sc i j)=1:=sol (low i)
    have eq:(∏j,sc i j)⁻¹=(hol z (low i))^k:=(eq_inv_of_mul_eq_one_left r).symm
    simp_rw [sign,←neg_one_mul (sc i _),prod_mul_distrib]
    have sg:(((-1:ℂ)^N)⁻¹)=(-1)^N:=by rw [←inv_pow];simp
    simp [eq,sg,mul_comm]
  have all:(∏i,∏j,I' i j)⁻¹=csFlux k z:=by
    rw [←Finset.prod_inv_distrib];simp_rw [row];rw [prod_mul_distrib]
    simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,←pow_two,csFlux]
  have inc(i j:Fin N):matter (q i j) (bgShift n m) A (gaugeDif z i j)=(I' i j)^(-m)*matter (q i j) n A (gaugeDif z i j):=single_bg_shift (regular i j) n _ m
  change (∏i,∏j,matter (q i j) (bgShift n m) A (gaugeDif z i j))=_
  simp_rw [inc,prod_mul_distrib,Finset.prod_zpow]
  change (∏i,∏j,I' i j)^(-m)*chirals F q n z=_
  rw [zpow_neg,←inv_zpow,all]
theorem chirals_nz {N:ℕ}{F:Fin 4→ℝ}{z:Point N}(R:regularFour (physicalY F) (hol z))(q:Fin N→Fin N→ℤ)(n:Fin 4→ℤ):chirals F q n z≠0:=by
  apply prod_ne_zero_iff.mpr;intro i _;apply prod_ne_zero_iff.mpr;intro j _
  have reg:Reg (liftΔ F) (gaugeDif z i j):=matter_regular (by rw [inv_fug_gauge];exact R i j)
  unfold matter factor;exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (off_poles reg.1)) (zpow_ne_zero _ (off_poles reg.2.1))) (zpow_ne_zero _ (off_poles reg.2.2.1))) (zpow_ne_zero _ (off_poles reg.2.2.2))
theorem flux_ratio {N k:ℕ}{F:Fin 4→ℝ}(total:∑i,F i=2*Real.pi){z:Point N}(R:regularFour (physicalY F) (hol z))
    (sol:∀u,fourRows k 1 (physicalY F) (hol z) u=1)(q:Fin N→Fin N→ℤ)(n:Fin 4→ℤ)(m:ℤ):
    chirals F q (bgShift n m) z/chirals F q n z=(csFlux k z)^m:=by rw [exact_flux total R sol, mul_div_cancel_right₀ _ (chirals_nz R q n)]
#print axioms flux_ratio
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
