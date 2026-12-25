import AdS4CFT3.TwistedABJMRankOneActualTrigonometricWeight
import AdS4CFT3.TwistedABJMRankThreeHalfTurnPairedFlavorCubic
/-! # Exact original abelian signed cancellation for every even level

Choose the balanced paired flavors Y=(p²,q²,-p⁻²,-q⁻²)
with physical half lift H=(p,q,i/p,i/q), p,q nonzero.
At every positive even level k, r↦−r is an involution of
ALL true regular relative-ratio roots τr^k=1, for arbitrary
nonzero τ; matter singular roots are not included and
regularity is preserved by the involution. For a square
root s of r, use i s as a square root of −r. The physical
Ramond factors of the two pairs are exchanged exactly,
with minus signs on the two lower chirals. Consequently,
for any paired balanced integer twists n₂=n₀,n₃=n₁,
W(−r)=(-1)^(1−g)W(r). The complete original signed active
index, including the exact multiplicity k of every
relative-ratio fiber, vanishes for EVEN genus. This is a
finite-rank physical family of exact phase cancellation,
not an assertion of its continuation to nonabelian N. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def halfTurnPhysicalHalfLift(p q:ℂ):Flavors:=![p,q,I/p,I/q]

theorem half_turn_paired_physical_lift {p q:ℂ}(np:p≠0)(nq:q≠0):
    PhysicalHalfLift (halfTurnFlavor (p^2) (q^2)) (halfTurnPhysicalHalfLift p q):=by
  constructor
  · intro i
    fin_cases i <;>simp [halfTurnFlavor,halfTurnPhysicalHalfLift,div_pow,mul_pow,inv_pow,Complex.I_sq,div_eq_mul_inv]
  · rw [Fin.prod_univ_four]
    simp [halfTurnPhysicalHalfLift]
    field_simp [np,nq] <;>simp [Complex.I_sq]

theorem half_turn_flavor_regular_neg {a b r:ℂ}(ha:a≠0)(hb:b≠0)
    (R:regular (halfTurnFlavor a b) r):regular (halfTurnFlavor a b) (-r):=by
  have N:(r+a)*(r+b)≠0:=by
    rw [←half_turn_flavor_numerator_scale ha hb]
    exact mul_ne_zero (mul_ne_zero ha hb) R.1
  have D:((-r)+a)*((-r)+b)≠0:=by
    rw [show (-r+a)*(-r+b)=(r-a)*(r-b) by ring,←half_turn_flavor_denominator]
    exact R.2
  refine ⟨?_,?_⟩
  · intro E
    have T:=half_turn_flavor_numerator_scale ha hb (-r)
    rw [E,mul_zero] at T
    exact D T.symm
  · rw [half_turn_flavor_denominator,show (-r-a)*(-r-b)=(r+a)*(r+b) by ring]
    exact N

def halfTurnRamondLetter(s:ℂ):ℂ:=s/(1-s^2)

theorem half_turn_ramond_lower_exchange {s:ℂ}(ns:s≠0):
    halfTurnRamondLetter (-I*s)= -halfTurnRamondLetter (I/s):=by
  unfold halfTurnRamondLetter
  have E:(-I*s)^2= -s^2:=by rw [mul_pow,neg_sq,Complex.I_sq,neg_one_mul]
  rw [E,sub_neg_eq_add]
  have N:(I/s)*s^2=I*s:=by field_simp [ns]
  have D:(1-(I/s)^2)*s^2=1+s^2:=by
    field_simp [ns]
    simp [Complex.I_sq] <;>ring
  rw [←mul_div_mul_right (I/s) (1-(I/s)^2) (pow_ne_zero _ ns),N,D,neg_mul,neg_div]

theorem half_turn_ramond_upper_exchange {s:ℂ}(ns:s≠0):
    halfTurnRamondLetter (-(1/s))=halfTurnRamondLetter s:=by
  unfold halfTurnRamondLetter
  have N:(-(1/s))*s^2= -s:=by field_simp [ns]
  have D:(1-(-(1/s))^2)*s^2= -(1-s^2):=by field_simp [ns] <;>ring
  rw [←mul_div_mul_right (-(1/s)) (1-(-(1/s))^2) (pow_ne_zero _ ns),N,D,neg_div_neg_eq]

theorem half_turn_scalar_lower_ramond_exchange {p s:ℂ}(np:p≠0)(ns:s≠0):
    halfTurnRamondLetter (p/(I*s))=-halfTurnRamondLetter ((I/p)*s):=by
  have A:p/(I*s)= -I*(p/s):=by
    field_simp [ns,Complex.I_ne_zero]
    simp [Complex.I_sq] <;>ring
  have B:(I/p)*s=I/(p/s):=by field_simp [np,ns]
  rw [A,B]
  exact half_turn_ramond_lower_exchange (div_ne_zero np ns)

theorem half_turn_scalar_upper_ramond_exchange {p s:ℂ}(np:p≠0)(ns:s≠0):
    halfTurnRamondLetter ((I/p)*(I*s))=halfTurnRamondLetter (p/s):=by
  have A:(I/p)*(I*s)= -(1/(p/s)):=by
    field_simp [np,ns]
    simp [Complex.I_sq] <;>ring
  rw [A]
  exact half_turn_ramond_upper_exchange (div_ne_zero np ns)

theorem half_turn_paired_lifted_ramond_shift {p q s:ℂ}(np:p≠0)(nq:q≠0)(ns:s≠0):
    let H:=halfTurnPhysicalHalfLift p q
    liftedRamond H 1 (I*s) 0= -liftedRamond H 1 s 2∧
    liftedRamond H 1 (I*s) 1= -liftedRamond H 1 s 3∧
    liftedRamond H 1 (I*s) 2=liftedRamond H 1 s 0∧
    liftedRamond H 1 (I*s) 3=liftedRamond H 1 s 1:=by
  dsimp only
  have E0:liftedRamond (halfTurnPhysicalHalfLift p q) 1 (I*s) 0=halfTurnRamondLetter (p/(I*s)):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,div_eq_mul_inv]
  have E1:liftedRamond (halfTurnPhysicalHalfLift p q) 1 (I*s) 1=halfTurnRamondLetter (q/(I*s)):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,div_eq_mul_inv]
  have E2:liftedRamond (halfTurnPhysicalHalfLift p q) 1 (I*s) 2=halfTurnRamondLetter ((I/p)*(I*s)):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,mul_assoc]
  have E3:liftedRamond (halfTurnPhysicalHalfLift p q) 1 (I*s) 3=halfTurnRamondLetter ((I/q)*(I*s)):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,mul_assoc]
  have F0:liftedRamond (halfTurnPhysicalHalfLift p q) 1 s 0=halfTurnRamondLetter (p/s):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,div_eq_mul_inv]
  have F1:liftedRamond (halfTurnPhysicalHalfLift p q) 1 s 1=halfTurnRamondLetter (q/s):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,div_eq_mul_inv]
  have F2:liftedRamond (halfTurnPhysicalHalfLift p q) 1 s 2=halfTurnRamondLetter ((I/p)*s):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,mul_assoc]
  have F3:liftedRamond (halfTurnPhysicalHalfLift p q) 1 s 3=halfTurnRamondLetter ((I/q)*s):=by
    simp [liftedRamond,physicalHalfRatio,halfTurnPhysicalHalfLift,halfTurnRamondLetter,mul_assoc]
  rw [E0,E1,E2,E3,F0,F1,F2,F3]
  exact ⟨half_turn_scalar_lower_ramond_exchange np ns,half_turn_scalar_lower_ramond_exchange nq ns,
    half_turn_scalar_upper_ramond_exchange np ns,half_turn_scalar_upper_ramond_exchange nq ns⟩

theorem rank_one_paired_flux_ratio_antipodal_weight {p q r:ℂ}(np:p≠0)(nq:q≠0)(nr:r≠0)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(E2:n 2=n 0)(E3:n 3=n 1):
    rankOneRatioOrbitalWeight g n k (halfTurnPhysicalHalfLift p q) (-r)=
      (-1:ℂ)^(1-(g:ℤ))*rankOneRatioOrbitalWeight g n k (halfTurnPhysicalHalfLift p q) r:=by
  obtain ⟨s,S⟩:=exists_complex_square_root r
  have ns:s≠0:=by intro E;rw [E,zero_pow (by decide)] at S;exact nr S.symm
  have Si:(I*s)^2= -r:=by rw [mul_pow,Complex.I_sq,S,neg_one_mul]
  let H:=halfTurnPhysicalHalfLift p q
  rw [rank_one_ratio_weight_arbitrary_square_root g n Bn k H (mul_ne_zero Complex.I_ne_zero ns) Si,
    rank_one_ratio_weight_arbitrary_square_root g n Bn k H ns S]
  obtain ⟨A0,A1,A2,A3⟩:=half_turn_paired_lifted_ramond_shift np nq ns
  change ((k:ℂ)^2)^((g:ℤ)-1)*(∏a:Fin 4,liftedRamond H 1 (I*s) a^(1-(g:ℤ)-n a))=
    (-1:ℂ)^(1-(g:ℤ))*(((k:ℂ)^2)^((g:ℤ)-1)*∏a:Fin 4,liftedRamond H 1 s a^(1-(g:ℤ)-n a))
  rw [Fin.prod_univ_four,Fin.prod_univ_four,A0,A1,A2,A3,E2,E3]
  rw [Fin.sum_univ_four,E2,E3] at Bn
  have Sum:(1-(g:ℤ)-n 0)+(1-(g:ℤ)-n 1)=1-(g:ℤ):=by omega
  let e0:ℤ:=1-(g:ℤ)-n 0
  let e1:ℤ:=1-(g:ℤ)-n 1
  let w(i:Fin 4):ℂ:=liftedRamond H 1 s i
  let K:ℂ:=((k:ℂ)^2)^((g:ℤ)-1)
  change K*((-w 2)^e0*(-w 3)^e1*(w 0)^e0*(w 1)^e1)=
    (-1:ℂ)^(1-(g:ℤ))*(K*((w 0)^e0*(w 1)^e1*(w 2)^e0*(w 3)^e1))
  rw [show -w 2=(-1)*w 2 by ring,show -w 3=(-1)*w 3 by ring,mul_zpow,mul_zpow]
  have F:(-1:ℂ)^e0*(-1:ℂ)^e1=(-1:ℂ)^(1-(g:ℤ)):=by rw [←zpow_add₀ (neg_ne_zero.mpr one_ne_zero)];exact congrArg (fun j:ℤ=>(-1:ℂ)^j) Sum
  calc
    _=((-1:ℂ)^e0*(-1:ℂ)^e1)*(K*((w 0)^e0*(w 1)^e1*(w 2)^e0*(w 3)^e1)):=by ring
    _=_:=by rw [F]

def rankOnePairedRatioHalfTurn {a b τ:ℂ}(ha:a≠0)(hb:b≠0)(nt:τ≠0){k:ℕ}(hk:0<k)(Ek:Even k)
    (r:↥(rankOneRegularRatioFinset k τ (halfTurnFlavor a b))):
    ↥(rankOneRegularRatioFinset k τ (halfTurnFlavor a b)):=
  ⟨-r.val,(rank_one_regular_ratio_mem_iff hk nt _ _).mpr (by
    obtain ⟨R,T⟩:=(rank_one_regular_ratio_mem_iff hk nt _ _).mp r.property
    rw [Ek.neg_pow]
    exact ⟨half_turn_flavor_regular_neg ha hb R,T⟩)⟩

theorem rank_one_paired_ratio_half_turn_involutive {a b τ:ℂ}(ha:a≠0)(hb:b≠0)(nt:τ≠0){k:ℕ}(hk:0<k)(Ek:Even k):
    Function.Involutive (rankOnePairedRatioHalfTurn ha hb nt hk Ek):=by
  intro r;apply Subtype.ext;change -(-r.val)=r.val;rw [neg_neg]

theorem rank_one_even_level_paired_flux_actual_index_parity {p q τ:ℂ}(np:p≠0)(nq:q≠0)(nt:τ≠0)
    {k:ℕ}(hk:0<k)(Ek:Even k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    originalActiveAllGenusIndex g n Bn 1 k τ ny B H=
      (-1:ℂ)^(1-(g:ℤ))*originalActiveAllGenusIndex g n Bn 1 k τ ny B H:=by
  dsimp only
  let Y:=halfTurnFlavor (p^2) (q^2)
  let H:=halfTurnPhysicalHalfLift p q
  let e:Equiv.Perm (↥(rankOneRegularRatioFinset k τ Y)):=Function.Involutive.toPerm _
    (rank_one_paired_ratio_half_turn_involutive (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nt hk Ek)
  rw [rank_one_complete_original_index_ratio_sum hk nt (half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq))
    (half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq))]
  have F:=Equiv.sum_comp e (fun r=>rankOneRatioOrbitalWeight g n k H r.val)
  have A(r:↥(rankOneRegularRatioFinset k τ Y)):rankOneRatioOrbitalWeight g n k H (e r).val=
      (-1:ℂ)^(1-(g:ℤ))*rankOneRatioOrbitalWeight g n k H r.val:=by
    have T:=((rank_one_regular_ratio_mem_iff hk nt _ _).mp r.property).2
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at T;exact zero_ne_one T
    change rankOneRatioOrbitalWeight g n k H (-r.val)=_
    exact rank_one_paired_flux_ratio_antipodal_weight np nq nr g n Bn k E2 E3
  simp_rw [A] at F
  rw [←mul_sum] at F
  change (k:ℂ)*(∑r:↥(rankOneRegularRatioFinset k τ Y),rankOneRatioOrbitalWeight g n k H r.val)=_
  calc
    _=(k:ℂ)*((-1:ℂ)^(1-(g:ℤ))*(∑r:↥(rankOneRegularRatioFinset k τ Y),rankOneRatioOrbitalWeight g n k H r.val)):=by rw [F]
    _=_:=by ring

theorem rank_one_even_level_even_genus_paired_flux_actual_index_zero {p q τ:ℂ}(np:p≠0)(nq:q≠0)(nt:τ≠0)
    {k:ℕ}(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    originalActiveAllGenusIndex g n Bn 1 k τ ny B H=0:=by
  dsimp only
  have E:=rank_one_even_level_paired_flux_actual_index_parity np nq nt hk Ek g n Bn E2 E3
  dsimp only at E
  obtain ⟨m,M⟩:=Eg
  have D:1-(g:ℤ)=2*(-(m:ℤ))+1:=by omega
  rw [D,zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_mul] at E
  norm_num at E
  linear_combination E/2

#print axioms half_turn_paired_physical_lift
#print axioms rank_one_paired_flux_ratio_antipodal_weight
#print axioms rank_one_even_level_even_genus_paired_flux_actual_index_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
