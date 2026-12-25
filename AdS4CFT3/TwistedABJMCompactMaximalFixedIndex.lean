import AdS4CFT3.TwistedABJMMaximalCenterUnitReality
/-! # Sign of the original compact maximal-center genus-three index
The ratio of the chosen d-th-root representatives is not chosen on
the unit circle by hand: the two Bethe equations force its d-th
power to τ⁻¹. Balanced fugacities make the chiral factor real. For even
d the entire physical center-fixed sector is nonnegative, and off its
regular divisors it vanishes precisely on a charged Jacobian degeneracy.
Nothing restricts contributions from other stabilizer classes. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}

def chosenFixedRatio (d:ℕ)(hd:0<d)(τ:ℂ)(Y:Flavors)(a:admissibleUnit τ (powered d Y)):ℂ:=
  let P:=actualOneVacuum τ (powered d Y) a
  rootSection d hd P.val.val.2 P.property.2 0/rootSection d hd P.val.val.1 P.property.1 0

theorem chosen_ratio_power (hd:0<d)(τ:ℂ)(Y:Flavors)(a:admissibleUnit τ (powered d Y)):
    (chosenFixedRatio d hd τ Y a)^d=τ⁻¹:=by
  let P:=actualOneVacuum τ (powered d Y) a
  let x:=sortedSpectrum P.val.val.1 P.property.1
  let y:=sortedSpectrum P.val.val.2 P.property.2
  have S:solutions 1 τ (powered d Y) x y:=sorted_solution _ _ P.val.property.2.1
  have low:=S.1 0;have high:=S.2 0
  simp only [lowRow,highRow,pow_one,Fin.prod_univ_one] at low high
  have ratio:=(singleton_Bethe_coordinates τ (powered d Y) low high).2.1
  simpa only [chosenFixedRatio,div_pow,rootSection,nth_valid,P,x,y] using ratio

theorem quartet_nonzero_off_poles (Y:Flavors){r:ℂ}(nr:r≠0)(safe:regular Y r):
    relativeMatter Y r≠0:=by
  have n:=mul_ne_zero safe.2 safe.1
  have target:(r-Y 0)*(r-Y 1)*(1-Y 2*r)*(1-Y 3*r)=denominator Y r*numerator Y r:=by
    unfold denominator numerator;ring
  rw [relativeMatter,target];exact div_ne_zero n (pow_ne_zero 2 nr)

theorem true_regular_full_center_phase (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (u:∀a,‖Y a‖=1)(t:‖τ‖=1)(balance:flavorMonomial Y=1)(a:admissibleUnit τ (powered d Y)):
    let r:=chosenFixedRatio d hd τ Y a
    (∑Q∈maximalCenterList h hd τ Y,genuineFixedWeight Q)=(realFixedIndex d ω Y r:ℂ):=by
  let r:=chosenFixedRatio d hd τ Y a
  have P:r^d=τ⁻¹:=chosen_ratio_power hd τ Y a
  have U:‖r‖=1:=genuine_root_is_compact t P
  have safe:regular (powered d Y) (r^d):=by rw [P];exact a.2.2
  have nz(i):Y i≠0:=by intro n;have e:=u i;rw [n,norm_zero] at e;exact zero_ne_one e
  exact (whole_regular_maximal_fixed_index h hd τ Y nz a).trans (full_closed_orbit_is_real h Y r u U balance safe)

theorem actual_even_maximal_index_nonnegative (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (u:∀i,‖Y i‖=1)(t:‖τ‖=1)(balance:flavorMonomial Y=1)(par:Even d):
    let Z:=∑Q∈maximalCenterList h hd τ Y,genuineFixedWeight Q
    Z.im=0 ∧ 0≤Z.re:=by
  by_cases a:admissibleUnit τ (powered d Y)
  · let r:=chosenFixedRatio d hd τ Y a
    have P:r^d=τ⁻¹:=chosen_ratio_power hd τ Y a
    have nz(i):Y i≠0:=by intro n;have e:=u i;rw [n,norm_zero] at e;exact zero_ne_one e
    dsimp only;rw [whole_regular_maximal_fixed_index h hd τ Y nz a]
    exact even_compact_fixed_nonnegative h Y r u (genuine_root_is_compact t P) balance (by rw [P];exact a.2.2) par
  · dsimp only;rw [maximal_fixed_index_on_divisor h hd τ Y a];simp

theorem original_index_detects_charged_mode (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (u:∀i,‖Y i‖=1)(t:‖τ‖=1)(balance:flavorMonomial Y=1)(a:admissibleUnit τ (powered d Y)):
    let r:=chosenFixedRatio d hd τ Y a
    ((∑Q∈maximalCenterList h hd τ Y,genuineFixedWeight Q)≠0 ↔
      ∀s∈univ.erase (0:Fin d),realTransverseMode d ω Y r s≠0):=by
  let r:=chosenFixedRatio d hd τ Y a
  have P:r^d=τ⁻¹:=chosen_ratio_power hd τ Y a
  have U:‖r‖=1:=genuine_root_is_compact t P
  have safe:regular (powered d Y) (r^d):=by rw [P];exact a.2.2
  have nr:r^d≠0:=by rw [P];exact inv_ne_zero a.1
  have nz(i):Y i≠0:=by intro n;have e:=u i;rw [n,norm_zero] at e;exact zero_ne_one e
  dsimp only;rw [whole_regular_maximal_fixed_index h hd τ Y nz a]
  exact compact_index_nonzero_iff h Y r u U balance safe (quartet_nonzero_off_poles _ nr safe)

#print axioms actual_even_maximal_index_nonnegative
#print axioms original_index_detects_charged_mode
end AdS4CFT3.Twisted.CyclicSector
