import AdS4CFT3.D4FluxActualFormCartanSignedHarmonicRank
import AdS4CFT3.D4FluxActualNullHodgeDiagonalFormula
import AdS4CFT3.D4FluxActualFormCartanShellRank

/-! # Explicit integer full-Cartan signed Hodge shell multiplicity

The actual null exterior Hodge diagonal is an explicitly
verified integer: zero unless precisely one null slot is
occupied in each plane, otherwise the parity of the odd
null slots. Sum those genuine exterior signs over the
actual four-weight homogeneous tensor labels to obtain
the true integer trace. The trace of half(1±star)
therefore gives an exact nonnegative integer rank and
its signed harmonic difference.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedTraceArithmetic
open D4FluxActualFormCartanHodgeTrace (cartanShellStar actual_cartan_shell_trace)
open D4FluxActualFormCartanSignedShellRank (SignedCartanShell true_signed_cartan_shell_trace)
open D4FluxActualFormCartanSignedHarmonicRank (SignedCartanHarm exact_signed_cartan_harm_rank)
open D4FluxActualFormCartanShellRank (CartanFormLabel formCartanShell true_form_shell_rank_card formShellMultiplicity exact_form_cartan_shell_rank)
open D4FluxActualNullHodgeDiagonalFormula (diagonalInt exact_diagonal)
open D4FluxActualClosedMiddleFormSplit (eps)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def signedInteger (h:Bool):ℤ:=if h then 1 else -1
theorem signed_integer_cast (h:Bool):(signedInteger h:ℂ)=eps h:=by cases h <;>norm_num [signedInteger,eps]

def cartanExteriorTrace (n:ℕ) (q:Fin 4→ℤ):ℤ:=∑i:CartanFormLabel n 4 q,diagonalInt i.val.2.val

theorem actual_cartan_shell_integer_trace (n:ℕ) (q:Fin 4→ℤ):
    LinearMap.trace ℂ (formCartanShell n 4 q) (cartanShellStar n q)=(cartanExteriorTrace n q:ℂ):=by
  rw [actual_cartan_shell_trace,cartanExteriorTrace,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact exact_diagonal _ i.val.2.2

def signedShellMultiplicity (n:ℕ) (h:Bool) (q:Fin 4→ℤ):ℕ:=
  Int.toNat (((formShellMultiplicity n 4 q:ℤ)+signedInteger h*cartanExteriorTrace n q)/2)

theorem true_signed_cartan_shell_integer (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    2*(Module.finrank ℂ (SignedCartanShell n h q):ℤ)=
      (formShellMultiplicity n 4 q:ℤ)+signedInteger h*cartanExteriorTrace n q:=by
  have E:=true_signed_cartan_shell_trace n h q
  rw [←actual_cartan_shell_trace,actual_cartan_shell_integer_trace,
    ←true_form_shell_rank_card,exact_form_cartan_shell_rank,←signed_integer_cast] at E
  have J:((2*(Module.finrank ℂ (SignedCartanShell n h q):ℤ)):ℂ)=
      (((formShellMultiplicity n 4 q:ℤ)+signedInteger h*cartanExteriorTrace n q):ℂ):=by
    push_cast
    linear_combination 2*E
  exact_mod_cast J

theorem exact_signed_shell_multiplicity (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    Module.finrank ℂ (SignedCartanShell n h q)=signedShellMultiplicity n h q:=by
  have E:=true_signed_cartan_shell_integer n h q
  unfold signedShellMultiplicity
  rw [←E]
  omega

def signedHarmMultiplicity (n:ℕ) (h:Bool) (q:Fin 4→ℤ):ℕ:=
  signedShellMultiplicity n h q-if n<2 then 0 else signedShellMultiplicity (n-2) h q

theorem exact_signed_harm_multiplicity (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    Module.finrank ℂ (SignedCartanHarm n h q)=signedHarmMultiplicity n h q:=by
  rw [exact_signed_cartan_harm_rank,exact_signed_shell_multiplicity,exact_signed_shell_multiplicity,signedHarmMultiplicity]

end D4FluxActualFormCartanSignedTraceArithmetic
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedTraceArithmetic.exact_signed_harm_multiplicity
