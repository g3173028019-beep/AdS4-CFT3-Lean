import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
/-!
# Exact cancellation polynomial for the original RR ancestor i=3,k=1

This is only the rational arithmetic of its previously archived
literal numerator and cancellation factor. The original shifted
degree-12 primary polynomial is factored out before the final
short product equality. No new physical definition, value or
coefficient is supplied by this proof.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellData
theorem polynomial17 (J:ℚ):
    ((J + 1)*(2*J + 7)*(2*J + 9))*(65*(2*(J+2) + 9)*(2*(J+2) + 11)*(3*(J+2)^12 + 216*(J+2)^11 + 7588*(J+2)^10 + 170160*(J+2)^9 + 2684554*(J+2)^8 + 31109088*(J+2)^7 + 269126524*(J+2)^6 + 1734315120*(J+2)^5 + 8159428493*(J+2)^4 + 26809891896*(J+2)^3 + 56781337088*(J+2)^2 + 67563769920*(J+2) + 33337839650))*(-(J+2)*((J+2) + 12)*((J+2) + 13)*((J+2) - 1*1)*(26*(J+2)^2 + 312*(J+2) + 1835/2))=
      (-5*(J + 1)^2*(J + 2)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(52*J^2 + 832*J + 3291)*(3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050))*(13*(2*J + 7)*(2*J + 9)/2):=by
  have Q:(3*(J+2)^12 + 216*(J+2)^11 + 7588*(J+2)^10 + 170160*(J+2)^9 + 2684554*(J+2)^8 + 31109088*(J+2)^7 + 269126524*(J+2)^6 + 1734315120*(J+2)^5 + 8159428493*(J+2)^4 + 26809891896*(J+2)^3 + 56781337088*(J+2)^2 + 67563769920*(J+2) + 33337839650)=(3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050):=by ring
  rw [Q]
  generalize (3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050) = X
  ring
#print axioms polynomial17
end AdS4CFT3.MellinOddRRAllOddSixthShellData
