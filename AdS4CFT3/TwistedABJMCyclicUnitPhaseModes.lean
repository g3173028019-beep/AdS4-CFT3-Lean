import AdS4CFT3.TwistedABJMCyclicSingleColorModes
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # Real transverse spectrum on the actual compact abelian sheet orbit
At unit-modulus fugacities and relative holonomy, each microscopic
chiral slope z/(1−z) has real part −1/2. The two positive and two
negative chiral orientations cancel these constants exactly, so the
complete edge is purely imaginary. Its opposite Fourier entries are
minus complex conjugates. The determinant of each two-node sector is
therefore the *real*, not necessarily positive, number
k²+|Σg|²−|G_s|², including the neutral s=0 cancellation. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}

theorem unit_letter_conjugate {z:ℂ}(unit:‖z‖=1)(safe:z≠1):
    conj (chiralSlope z)= -1-chiralSlope z:=by
  have nz:z≠0:=by intro h;rw [h,norm_zero] at unit;exact zero_ne_one unit
  have den:1-z≠0:=sub_ne_zero.mpr safe.symm
  have rev:1-z⁻¹=(z-1)/z:=by field_simp [nz]
  rw [chiralSlope,map_div₀,map_sub,map_one,←Complex.inv_eq_conj unit,rev]
  field_simp [nz,den,sub_ne_zero.mpr safe] <;>ring

theorem actual_circle_edge_imaginary (Y:Flavors)(r:ℂ)(u:∀a,‖Y a‖=1)(v:‖r‖=1)(R:regular Y r):
    conj (tangentEdge Y r)= -tangentEdge Y r:=by
  have nz(a):Y a≠0:=by intro h;have e:=u a;rw [h,norm_zero] at e;exact zero_ne_one e
  have norm(a):‖normalizedLetter Y r a‖=1:=by
    fin_cases a <;>simp [normalizedLetter,norm_mul,norm_div,u,v]
  have S(a):normalizedLetter Y r a≠1:=by
    have P:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
    have Q:regular (powered 1 Y) (r^1):=by rw [P,pow_one];exact R
    simpa only [pow_one] using protected_letters_safe (d:=1) Y r Q nz a
  rw [actual_slope_orientations Y r R nz]
  simp only [fourSlope,orientationDifference,map_sub,map_add,unit_letter_conjugate (norm _) (S _)]
  ring

theorem primitive_character_reflection (h:IsPrimitiveRoot ω d)(s t:Fin d):
    charValue ω (-t) s=conj (charValue ω t s):=by
  have unit:‖charValue ω t s‖=1:=by simp [charValue,norm_pow,h.norm'_eq_one (NeZero.ne d)]
  have nz:charValue ω t s≠0:=by intro z;rw [z,norm_zero] at unit;exact zero_ne_one unit
  rw [←Complex.inv_eq_conj unit]
  apply (mul_left_inj' nz).mp
  rw [←char_adds h,neg_add_cancel,inv_mul_cancel₀ nz]
  simp [charValue]

theorem circle_oriented_pair (h:IsPrimitiveRoot ω d)(g:Fin d→ℂ)(imag:∀t,conj (g t)= -g t)(s:Fin d):
    lowerFrequency ω g s= -conj (upperFrequency ω g s):=by
  unfold lowerFrequency upperFrequency
  rw [←Equiv.sum_comp (Equiv.neg (Fin d)) (fun t:Fin d=>g (-t)*charValue ω t s),map_sum,←sum_neg_distrib]
  apply sum_congr rfl;intro t _
  change g (-(-t))*charValue ω (-t) s= -conj (g t*charValue ω t s)
  rw [neg_neg,primitive_character_reflection h,map_mul,imag];ring

theorem real_frequency_mode (h:IsPrimitiveRoot ω d)(k:ℝ)(g:Fin d→ℂ)(imag:∀t,conj (g t)= -g t)(s:Fin d):
    pairMode (k:ℂ) ω g s=((k^2+‖orbitMean g‖^2-‖upperFrequency ω g s‖^2:ℝ):ℂ):=by
  have cm:conj (orbitMean g)= -orbitMean g:=by simp only [orbitMean,map_sum,imag,sum_neg_distrib]
  have M:(orbitMean g)^2= -((‖orbitMean g‖^2:ℝ):ℂ):=by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,cm];ring
  have F:upperFrequency ω g s*conj (upperFrequency ω g s)=((‖upperFrequency ω g s‖^2:ℝ):ℂ):=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [pairMode,circle_oriented_pair h g imag s,M,mul_neg,F];push_cast;ring

theorem microscopic_real_sheet_determinant (h:IsPrimitiveRoot ω d)(k:ℝ)(Y:Flavors)(r:ℂ)
    (u:∀a,‖Y a‖=1)(v:‖r‖=1)(R:regular (powered d Y) (r^d))(s:Fin d):
    pairMode (k:ℂ) ω (abelianSheetSlope (d:=d) ω Y r) s=
      ((k^2+‖orbitMean (abelianSheetSlope (d:=d) ω Y r)‖^2-
        ‖upperFrequency ω (abelianSheetSlope (d:=d) ω Y r) s‖^2:ℝ):ℂ):=by
  apply real_frequency_mode h
  intro t
  exact actual_circle_edge_imaginary Y (sheet ω t r) u
    (by simp [sheet,norm_mul,norm_pow,h.norm'_eq_one (NeZero.ne d),v])
    ((no_hidden_sheet_poles h (Nat.pos_of_ne_zero (NeZero.ne d)) Y r).mpr R t)

#print axioms actual_circle_edge_imaginary
#print axioms microscopic_real_sheet_determinant
end AdS4CFT3.Twisted.CyclicSector
