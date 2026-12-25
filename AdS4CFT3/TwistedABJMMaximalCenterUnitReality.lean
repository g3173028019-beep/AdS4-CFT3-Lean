import AdS4CFT3.TwistedABJMMaximalCenterIndex
import AdS4CFT3.TwistedABJMCyclicUnitPhaseModes
/-! # Phase, sign and possible vanishing of the full maximal center sector
In the compact physical chamber the reduced relative holonomy is
τ⁻¹. No independent unit-modulus hypothesis for the choice of its
d-th root is required. For balanced holonomies the quotient chiral
quartet is real; an even rank-equals-level fixed index is consequently
nonnegative, although individual transverse eigen-determinants need not
be positive. This sign statement does not extend to unrelated vacua. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}

def flavorMonomial (Y:Flavors):ℂ:=Y 0*Y 1*Y 2*Y 3

theorem unit_quartet_reversal (Y:Flavors)(r:ℂ)(u:∀a,‖Y a‖=1)(v:‖r‖=1):
    conj (relativeMatter Y r)*flavorMonomial Y=relativeMatter Y r:=by
  have nr:r≠0:=by intro e;rw [e,norm_zero] at v;exact zero_ne_one v
  have ny(a):Y a≠0:=by intro e;have h:=u a;rw [e,norm_zero] at h;exact zero_ne_one h
  simp only [relativeMatter,flavorMonomial,map_div₀,map_mul,map_sub,map_pow,map_one,
    ←Complex.inv_eq_conj v,←Complex.inv_eq_conj (u _)]
  field_simp [nr,ny] <;>ring

theorem quotient_quartet_real (Y:Flavors)(r:ℂ)(u:∀a,‖Y a‖=1)(v:‖r‖=1)(bal:flavorMonomial Y=1):
    ((relativeMatter (powered d Y) (r^d)).re:ℂ)=relativeMatter (powered d Y) (r^d):=by
  have py(a):‖powered d Y a‖=1:=by simp only [powered,norm_pow,u,one_pow]
  have pr:‖r^d‖=1:=by rw [norm_pow,v,one_pow]
  have pb:flavorMonomial (powered d Y)=1:=by
    simpa only [powered,flavorMonomial,←mul_pow,one_pow] using congrArg (fun z:ℂ=>z^d) bal
  exact Complex.conj_eq_iff_re.mp (by simpa only [pb,mul_one] using unit_quartet_reversal _ _ py pr)

def realTransverseMode (d:ℕ)[NeZero d](ω:ℂ)(Y:Flavors)(r:ℂ)(s:Fin d):ℝ:=
  (d:ℝ)^2+‖orbitMean (abelianSheetSlope (d:=d) ω Y r)‖^2-
    ‖upperFrequency ω (abelianSheetSlope ω Y r) s‖^2

def realFixedIndex (d:ℕ)[NeZero d](ω:ℂ)(Y:Flavors)(r:ℂ):ℝ:=
    (-1:ℝ)^((1*d)^2)*
      ((d:ℝ)^2*(∏s∈univ.erase (0:Fin d),realTransverseMode d ω Y r s))^2*
      (relativeMatter (powered d Y) (r^d)).re^d/((d:ℝ)^(2*d))^2

theorem full_closed_orbit_is_real (h:IsPrimitiveRoot ω d)(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(v:‖r‖=1)(bal:flavorMonomial Y=1)(R:regular (powered d Y) (r^d)):
    closedSingleCover d ω Y r=(realFixedIndex d ω Y r:ℂ):=by
  have each(s:Fin d):pairMode (d:ℂ) ω (abelianSheetSlope ω Y r) s=(realTransverseMode d ω Y r s:ℂ):=by
    simpa only [Complex.ofReal_natCast,realTransverseMode] using microscopic_real_sheet_determinant h (d:ℝ) Y r u v R s
  rw [closedSingleCover,realFixedIndex]
  simp only [each,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_prod,
    Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one,quotient_quartet_real Y r u v bal]

theorem even_compact_fixed_nonnegative (h:IsPrimitiveRoot ω d)(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(v:‖r‖=1)(bal:flavorMonomial Y=1)(R:regular (powered d Y) (r^d))(par:Even d):
    (closedSingleCover d ω Y r).im=0 ∧ 0≤(closedSingleCover d ω Y r).re:=by
  rw [full_closed_orbit_is_real h Y r u v bal R,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,?_⟩
  have ev:Even ((1*d)^2):=by simpa only [one_mul,pow_two] using par.mul_right d
  unfold realFixedIndex;rw [ev.neg_one_pow,one_mul]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (par.pow_nonneg _)) (sq_nonneg _)

theorem genuine_root_is_compact {τ r:ℂ}(T:‖τ‖=1)(locked:r^d=τ⁻¹):‖r‖=1:=by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).mp
  rw [←norm_pow,locked,norm_inv,T,inv_one]

/-- Off the torus divisors an even term can only vanish if a transverse
determinant vanishes: squared negative determinants are not cancellations. -/
theorem compact_index_nonzero_iff (h:IsPrimitiveRoot ω d)(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(v:‖r‖=1)(bal:flavorMonomial Y=1)(R:regular (powered d Y) (r^d))
    (chiral:relativeMatter (powered d Y) (r^d)≠0):
    closedSingleCover d ω Y r≠0 ↔∀s∈univ.erase (0:Fin d),realTransverseMode d ω Y r s≠0:=by
  have q:(relativeMatter (powered d Y) (r^d)).re≠0:=by
    intro z;apply chiral;rw [←quotient_quartet_real Y r u v bal,z,Complex.ofReal_zero]
  rw [full_closed_orbit_is_real h Y r u v bal R,Complex.ofReal_ne_zero]
  have dn:(d:ℝ)≠0:=by exact_mod_cast NeZero.ne d
  simp only [realFixedIndex,ne_eq,div_eq_zero_iff,mul_eq_zero,pow_eq_zero_iff',prod_eq_zero_iff,
    neg_ne_zero.mpr one_ne_zero,dn,q,false_and,false_or,and_false,or_false,not_exists,not_and]
  aesop

#print axioms even_compact_fixed_nonnegative
end AdS4CFT3.Twisted.CyclicSector
