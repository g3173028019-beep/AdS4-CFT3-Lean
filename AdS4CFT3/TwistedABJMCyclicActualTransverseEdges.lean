import AdS4CFT3.TwistedABJMCyclicResolvedChiralMode
import AdS4CFT3.TwistedABJMCyclicTangentScore
/-! # Explicit four-flavor ABJM transverse Jacobian entries
The node-to-node block is the sum of two negative R-charge chirals and
two positive inverse-fugacity chirals. Evaluating the full cyclic DFT
exposes the exact transverse poles and their correlated phases. No
approximation replaces a singular microscopic edge by a bounded one. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}

def normalizedLetter (Y:Flavors)(r:ℂ):Fin 4→ℂ:=![r/Y 0,r/Y 1,Y 2*r,Y 3*r]
def orientationDifference (f:Fin 4→ℂ):ℂ:=f 0+f 1-f 2-f 3
def fourSlope (Y:Flavors)(r:ℂ):ℂ:=orientationDifference (fun a=>chiralSlope (normalizedLetter Y r a))
def microscopicCharacter (ω:ℂ)(Y:Flavors)(d l:ℕ)(r:ℂ):ℂ:=
  ∑s:Fin d,(ω^s.val)^l*tangentEdge Y (sheet ω s r)

theorem log_numerator_letter (y r:ℂ):
    r*logDeriv (fun t:ℂ=>1-y*t) r= -chiralSlope (y*r):=by
  have e:HasDerivAt (fun t:ℂ=>1-y*t) (-y) r:=by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul y).const_sub (1:ℂ)
  rw [logDeriv_apply,e.deriv];unfold chiralSlope;ring

theorem log_denominator_letter (y r:ℂ)(nz:y≠0):
    r*logDeriv (fun t:ℂ=>y-t) r= -chiralSlope (r/y):=by
  have e:HasDerivAt (fun t:ℂ=>y-t) (-1) r:=by
    exact (hasDerivAt_id' r).const_sub y
  rw [logDeriv_apply,e.deriv]
  have f:1-r/y=(y-r)/y:=by field_simp [nz]
  rw [chiralSlope,f,div_div_div_cancel_right₀ nz];ring

theorem actual_slope_orientations (Y:Flavors)(r:ℂ)(reg:regular Y r)(nz:∀a,Y a≠0):
    tangentEdge Y r=fourSlope Y r:=by
  have n0:=mul_ne_zero_iff.mp reg.1
  have d0:=mul_ne_zero_iff.mp reg.2
  have dn:DifferentiableAt ℂ (numerator Y) r:=by unfold numerator;fun_prop
  have dd:DifferentiableAt ℂ (denominator Y) r:=by unfold denominator;fun_prop
  change r*logDeriv (fun z:ℂ=>(Y 0*Y 1)*(numerator Y z/denominator Y z)) r=_
  rw [logDeriv_const_mul r _ (mul_ne_zero (nz _) (nz _)),
    logDeriv_fun_div r reg.1 reg.2 dn dd]
  have ne:logDeriv (numerator Y) r=logDeriv (fun z:ℂ=>1-Y 2*z) r+logDeriv (fun z:ℂ=>1-Y 3*z) r:=
    logDeriv_fun_mul r n0.1 n0.2 (by fun_prop) (by fun_prop)
  have de:logDeriv (denominator Y) r=logDeriv (fun z:ℂ=>Y 0-z) r+logDeriv (fun z:ℂ=>Y 1-z) r:=
    logDeriv_fun_mul r d0.1 d0.2 (by fun_prop) (by fun_prop)
  rw [ne,de,mul_sub,mul_add,mul_add,log_numerator_letter,log_numerator_letter,
    log_denominator_letter _ _ (nz _),log_denominator_letter _ _ (nz _)]
  change _=chiralSlope (r/Y 0)+chiralSlope (r/Y 1)-chiralSlope (Y 2*r)-chiralSlope (Y 3*r)
  ring

theorem sheet_commutes_letters (Y:Flavors)(r:ℂ)(s:Fin d)(a:Fin 4):
    normalizedLetter Y (sheet ω s r) a=sheet ω s (normalizedLetter Y r a):=by
  fin_cases a <;>simp [normalizedLetter,sheet] <;>ring

theorem protected_letters_safe (Y:Flavors)(r:ℂ)(reg:regular (powered d Y) (r^d))(nz:∀a,Y a≠0):
    ∀a:Fin 4,(normalizedLetter Y r a)^d≠1:=by
  have n0:=mul_ne_zero_iff.mp reg.1;have d0:=mul_ne_zero_iff.mp reg.2
  have n2:(Y 2*r)^d≠1:=by intro h;apply n0.1;unfold powered;rw [←mul_pow,h,sub_self]
  have n3:(Y 3*r)^d≠1:=by intro h;apply n0.2;unfold powered;rw [←mul_pow,h,sub_self]
  have d0':(r/Y 0)^d≠1:=by
    rw [div_pow];intro h;apply d0.1;unfold powered;exact sub_eq_zero.mpr ((div_eq_one_iff_eq (pow_ne_zero d (nz _))).mp h).symm
  have d1':(r/Y 1)^d≠1:=by
    rw [div_pow];intro h;apply d0.2;unfold powered;exact sub_eq_zero.mpr ((div_eq_one_iff_eq (pow_ne_zero d (nz _))).mp h).symm
  intro a;fin_cases a <;>first|exact d0'|exact d1'|exact n2|exact n3

theorem sum_four_orientations {J:Type*}[Fintype J](m:J→ℂ)(q:J→Fin 4→ℂ):
    (∑s:J,m s*orientationDifference (q s))=orientationDifference (fun a=>∑s:J,m s*q s a):=by
  simp only [orientationDifference,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem actual_transverse_pole_formula (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ)
    (reg:regular (powered d Y) (r^d))(nz:∀a,Y a≠0)(l:Fin d):
    microscopicCharacter ω Y d l.val r=
      orientationDifference (fun a=>(d:ℂ)*(normalizedLetter Y r a)^(d-l.val)/(1-(normalizedLetter Y r a)^d)):=by
  have regularAt:=(no_hidden_sheet_poles hω hd Y r).mpr reg
  have e(s:Fin d):tangentEdge Y (sheet ω s r)=orientationDifference (fun a=>chiralSlope (sheet ω s (normalizedLetter Y r a))):=by
    rw [actual_slope_orientations _ _ (regularAt _) nz];simp only [fourSlope,sheet_commutes_letters]
  rw [microscopicCharacter];simp only [e,sum_four_orientations]
  apply congrArg orientationDifference;funext a
  exact actual_chiral_character hω hd (protected_letters_safe Y r reg nz a) l

/-- Pole position and relative residues of the modes agree up to z^l
exactly, not merely to leading order; at a root of unity the latter
is precisely the phase of the resonant sheet. -/
theorem charged_residue_locks (hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d):
    z^l.val*filteredSlope ω z d l.val=filteredSlope ω z d 0:=by
  rw [actual_chiral_character hω hd safe,neutral_chiral_mode hω hd safe]
  rw [←mul_div_assoc,show z^l.val*((d:ℂ)*z^(d-l.val))=(d:ℂ)*(z^l.val*z^(d-l.val)) by ring,
      ←pow_add,Nat.add_sub_of_le l.isLt.le]

#print axioms actual_slope_orientations
#print axioms actual_transverse_pole_formula
#print axioms charged_residue_locks
end AdS4CFT3.Twisted.CyclicSector
