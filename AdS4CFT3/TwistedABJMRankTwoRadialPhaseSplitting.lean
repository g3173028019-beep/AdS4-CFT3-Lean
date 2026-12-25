import AdS4CFT3.TwistedABJMRankTwoOneNodeCollision
import AdS4CFT3.TwistedABJMReflectionClosedCollision
/-! # Necessary rank-two collision geometry at unit topological twist
At |τ|=1 the exact product relation of a single collided node
forces |rs|=1. The reflection obstruction rules out both
unit-radius ratios and the two ratios having the same angular
phase. Therefore every matter-regular rank-two pure-Weyl
quotient collision necessarily has one ratio inside and one
outside the unit circle, with genuinely unequal angular
directions. This is a necessary physical constraint, not a
classification of the remaining asymmetric solutions. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

theorem two_ratio_unit_norm_product {r s τ:ℂ}{k:ℕ}(hk:0<k)
    (U:‖τ‖=1)(P:τ^2*(r*s)^k=1):‖r‖*‖s‖=1:=by
  have H:=congrArg norm P
  rw [norm_mul,norm_pow,U,one_pow,one_mul,norm_pow,norm_mul,norm_one] at H
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hk.ne').mp H

theorem reflected_two_ratio_closed(r:Fin 2→ℂ)(H:r 1=radialReflect (r 0)):
    RatioReflectionClosed r:=by
  refine ⟨Equiv.swap 0 1,?_⟩
  intro i
  fin_cases i
  · simpa using H
  · change r ((Equiv.swap (0:Fin 2) 1) 1)=radialReflect (r 1)
    rw [show (Equiv.swap (0:Fin 2) 1) 1=0 by decide,H,radialReflect_involutive]

theorem unit_product_common_phase_reflected {r s:ℂ}
    (P:‖r‖*‖s‖=1)(E:r/(‖r‖:ℂ)=s/(‖s‖:ℂ)):
    s=radialReflect r:=by
  have nr:‖r‖≠0:=(mul_ne_zero_iff.mp (by rw [P];norm_num)).1
  have ns:‖s‖≠0:=(mul_ne_zero_iff.mp (by rw [P];norm_num)).2
  have rnr:r≠0:=norm_ne_zero_iff.mp nr
  have C:conj r≠0:=(map_ne_zero _).2 rnr
  have A:(‖r‖:ℂ)≠0:=by exact_mod_cast nr
  have B:(‖s‖:ℂ)≠0:=by exact_mod_cast ns
  have M:= (div_eq_div_iff A B).mp E
  have K:s*(‖r‖:ℂ)=r*(‖s‖:ℂ):=M.symm
  have R:s=r*(‖s‖:ℂ)/(‖r‖:ℂ):=(eq_div_iff A).mpr K
  have S:s*conj r=1:=calc
    _=(r*(‖s‖:ℂ)/(‖r‖:ℂ))*conj r:=congrArg (fun v:ℂ=>v*conj r) R
    _=(r*conj r)*(‖s‖:ℂ)/(‖r‖:ℂ):=by ring
    _=(‖r‖:ℂ)*(‖s‖:ℂ):=by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [A]
    _=1:=by exact_mod_cast P
  apply mul_right_cancel₀ C
  rw [S,radialReflect,inv_mul_cancel₀ C]

theorem unit_product_nonreflection_radial_phase(r:Fin 2→ℂ)
    (P:‖r 0‖*‖r 1‖=1)(H:¬RatioReflectionClosed r):
    (‖r 0‖<1∧1<‖r 1‖∨‖r 1‖<1∧1<‖r 0‖)∧
      r 0/(‖r 0‖:ℂ)≠r 1/(‖r 1‖:ℂ):=by
  have N0:‖r 0‖≠1:=by
    intro E
    have N1:‖r 1‖=1:=by rwa [E,one_mul] at P
    apply H
    apply compact_ratio_spectrum_reflection_closed
    intro i;fin_cases i <;> assumption
  constructor
  · rcases lt_or_gt_of_ne N0 with A|A
    · left;refine ⟨A,?_⟩
      by_contra! B
      have C:‖r 0‖*‖r 1‖≤‖r 0‖:=by simpa using mul_le_mul_of_nonneg_left B (norm_nonneg (r 0))
      linarith
    · right;refine ⟨?_,A⟩
      by_contra! B
      have C:‖r 0‖≤‖r 0‖*‖r 1‖:=by simpa using mul_le_mul_of_nonneg_left B (norm_nonneg (r 0))
      linarith
  · intro E
    exact H (reflected_two_ratio_closed r (unit_product_common_phase_reflected P E))

theorem rank_two_lower_collision_radial_phase_split {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (Ut:‖τ‖=1)(Uy:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 2)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:lowerTuple z 0=lowerTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 1/lowerTuple z 0
    (‖r‖<1∧1<‖s‖∨‖s‖<1∧1<‖r‖)∧r/(‖r‖:ℂ)≠s/(‖s‖:ℂ):=
  by
    let f(i:Fin 2):ℂ:=upperTuple z i/lowerTuple z 0
    have P:τ^2*(f 0*f 1)^k=1:=(rank_two_lower_repeated_ratio_equations hk ny B z R Q C).2.2.2.2
    have A:=two_ratio_unit_norm_product hk Ut P
    have H:¬RatioReflectionClosed f:=lower_collision_ratio_reflection_forbidden hk Uy ny B z R Q (by decide) C
    exact unit_product_nonreflection_radial_phase f A H

theorem rank_two_upper_collision_radial_phase_split {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}
    (Ut:‖τ‖=1)(Uy:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 2)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:upperTuple z 0=upperTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 0/lowerTuple z 1
    (‖r‖<1∧1<‖s‖∨‖s‖<1∧1<‖r‖)∧r/(‖r‖:ℂ)≠s/(‖s‖:ℂ):=
  by
    let f(i:Fin 2):ℂ:=upperTuple z 0/lowerTuple z i
    have P:τ^2*(f 0*f 1)^k=1:=(rank_two_upper_repeated_ratio_equations hk ny B z R Q C).2.2.2.2
    have A:=two_ratio_unit_norm_product hk Ut P
    have H:¬RatioReflectionClosed f:=upper_collision_ratio_reflection_forbidden hk Uy ny B z R Q (by decide) C
    exact unit_product_nonreflection_radial_phase f A H

#print axioms rank_two_lower_collision_radial_phase_split
#print axioms rank_two_upper_collision_radial_phase_split
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
