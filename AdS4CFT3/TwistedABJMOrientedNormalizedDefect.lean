import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
import AdS4CFT3.TwistedABJMClosedSquareNormalizedDefects
/-! # Explicit label-level normalized defect transport
A same-chirality doublet exchange changes an actual normalized
matter letter only by the corresponding label exchange. This
keeps the individual physical zero/pole factors explicit when
gluing the two original square charts of a shared-edge overlap.
Use these small equations rather than reducing the entire
six-row physical statement by definitional equality. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape

theorem denominator_exchange_normalized_letter(Y:Flavors)(r:ℂ)(a:Fin 4):
    normalizedLetter (orientDoublets Y true false) r a=
      normalizedLetter Y r (Equiv.swap 0 1 a):=by
  fin_cases a <;>rfl

theorem numerator_exchange_normalized_letter(Y:Flavors)(r:ℂ)(a:Fin 4):
    normalizedLetter (orientDoublets Y false true) r a=
      normalizedLetter Y r (Equiv.swap 2 3 a):=by
  fin_cases a <;>rfl

theorem denominator_exchange_letter_defect(Y:Flavors)(r:ℂ)(a:Fin 4):
    letterDefect (orientDoublets Y true false) r a=
      letterDefect Y r (Equiv.swap 0 1 a):=by
  unfold letterDefect
  rw [denominator_exchange_normalized_letter]

theorem numerator_exchange_letter_defect(Y:Flavors)(r:ℂ)(a:Fin 4):
    letterDefect (orientDoublets Y false true) r a=
      letterDefect Y r (Equiv.swap 2 3 a):=by
  unfold letterDefect
  rw [numerator_exchange_normalized_letter]

#print axioms denominator_exchange_letter_defect
#print axioms numerator_exchange_letter_defect
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
