import AdS4CFT3.TwistedABJMMaximalCenterVacuum
import AdS4CFT3.TwistedABJMFixedSectorSum
import AdS4CFT3.TwistedABJMCyclicSingleColorModes
/-! # Entire genus-three center-fixed index for N=k at any positive level
There is either a single genuine Weyl orbit, with all d charged sheets
included, or no regular orbit on the indicated quotient divisor. The
enumerating finite set is proved complete; no arbitrary finite support
or assumption of completeness about a numerical root list is used.
The result remains a sector of the full ABJM index. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Matrix
variable {d:ℕ}[NeZero d]{ω:ℂ}

def maximalCenterList (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors):
    Finset (EqualFixed (1*d) ω (d*1) τ Y):=
  if a:admissibleUnit τ (powered d Y) then
    {(equal_rank_vacuum_equivalence h hd 1 1 τ Y).symm (actualOneVacuum τ (powered d Y) a)}
  else ∅

theorem all_original_maximal_orbits_listed (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (Q:EqualFixed (1*d) ω (d*1) τ Y):Q∈maximalCenterList h hd τ Y:=by
  let e:=equal_rank_vacuum_equivalence h hd 1 1 τ Y
  let a:admissibleUnit τ (powered d Y):=(unlabelled_level_one_classification (e Q)).1
  rw [maximalCenterList,dif_pos a,mem_singleton]
  apply e.injective
  change e Q=e (e.symm (actualOneVacuum τ (powered d Y) a))
  rw [e.apply_symm_apply];exact (at_most_one_unit τ (powered d Y)).allEq _ _

def relativeMatter (Y:Flavors)(r:ℂ):ℂ:=
    ((r-Y 0)*(r-Y 1)*(1-Y 2*r)*(1-Y 3*r))/r^2

def closedSingleCover (d:ℕ)[NeZero d](ω:ℂ)(Y:Flavors)(r:ℂ):ℂ:=
    (-1:ℂ)^((1*d)^2)*
      ((d:ℂ)^2*(∏s∈univ.erase (0:Fin d),pairMode (d:ℂ) ω (abelianSheetSlope ω Y r) s))^2*
      (relativeMatter (powered d Y) (r^d))^d/((d:ℂ)^(2*d))^2

theorem reduced_one_handle_formula (ω:ℂ)(τ:ℂ)(Y:Flavors)(u v:Fin 1→ℂ)
    (nu:u 0≠0)(nv:v 0≠0)
    (S:solutions 1 τ (powered d Y) (quotientPoint d u) (quotientPoint d v)):
    lowerFourierWeight ω d 1 1 τ Y u v=closedSingleCover d ω Y (v 0/u 0):=by
  let x:=(u 0)^d;let y:=(v 0)^d
  have xn:x≠0:=pow_ne_zero d nu;have yn:y≠0:=pow_ne_zero d nv
  have C:chiralNumerator (powered d Y) (quotientPoint d u) (quotientPoint d v)=fourChirals (powered d Y) x y:=by
    simp only [chiralNumerator,Fin.prod_univ_one,x,y,quotientPoint]
  have F:fullDenominator (quotientPoint d u) (quotientPoint d v)=x*y:=simple_cartan_den _ _
  have ratio:y/x=(v 0/u 0)^d:=(div_pow _ _ _).symm
  have row:fourChirals (powered d Y) x y=relativeMatter (powered d Y) ((v 0/u 0)^d)*(x*y)^2:=by
    rw [←ratio];apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero xn yn))).mp
    exact regular_relative_denominator (powered d Y) x y xn yn
  rw [lowerFourierWeight,original_on_solutions S,neutral_color_jacobian,full_one_color_transverse,C,F,row]
  simp only [Nat.mul_one,Nat.one_mul,Nat.cast_one,one_pow,mul_one,closedSingleCover,mul_pow]
  have D:(d:ℂ)≠0:=by exact_mod_cast NeZero.ne d
  have nz:x*y≠0:=mul_ne_zero xn yn
  field_simp [nz,xn,yn,D] <;>ring

theorem whole_regular_maximal_fixed_index (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (yn:∀a,Y a≠0)(a:admissibleUnit τ (powered d Y)):
    let P:=actualOneVacuum τ (powered d Y) a
    let x:=rootSection d hd P.val.val.1 P.property.1
    let y:=rootSection d hd P.val.val.2 P.property.2
    (∑Q∈maximalCenterList h hd τ Y,genuineFixedWeight Q)=closedSingleCover d ω Y (y 0/x 0):=by
  dsimp only
  let P:=actualOneVacuum τ (powered d Y) a
  let x:=rootSection d hd P.val.val.1 P.property.1
  let y:=rootSection d hd P.val.val.2 P.property.2
  have S:solutions 1 τ (powered d Y) (quotientPoint d x) (quotientPoint d y):=by
    dsimp only [x,y];rw [sorted_powers,sorted_powers];exact sorted_solution _ _ P.val.property.2.1
  rw [maximalCenterList,dif_pos a,sum_singleton,corrected_weight_on_inverse h hd yn P]
  exact reduced_one_handle_formula ω τ Y x y
    (root_section_nonzero d hd _ _ P.val.property.1.1 0) (root_section_nonzero d hd _ _ P.val.property.1.2 0) S

theorem maximal_fixed_index_on_divisor (h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (wall:¬admissibleUnit τ (powered d Y)):
    (∑Q∈maximalCenterList h hd τ Y,genuineFixedWeight Q)=0:=by
  rw [maximalCenterList,dif_neg wall,sum_empty]

#print axioms all_original_maximal_orbits_listed
#print axioms whole_regular_maximal_fixed_index
end AdS4CFT3.Twisted.CyclicSector
