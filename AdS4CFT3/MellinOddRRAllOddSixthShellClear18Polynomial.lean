import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
/-!
# Exact cancellation polynomial for the original RR ancestor i=3,k=2

This is only the rational arithmetic of its previously archived
literal numerator and cancellation factor. The original shifted
degree-12 primary polynomial is factored out before the final
short product equality. No new physical definition, value or
coefficient is supplied by this proof.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellData
theorem polynomial18 (J:ℚ):
    ((J + 1)*(2*J + 7)*(2*J + 9)*(J + 3)*(2*J + 11)*(2*J + 13))*(65*(2*(J+4) + 9)*(2*(J+4) + 11)*(3*(J+4)^12 + 216*(J+4)^11 + 7588*(J+4)^10 + 170160*(J+4)^9 + 2684554*(J+4)^8 + 31109088*(J+4)^7 + 269126524*(J+4)^6 + 1734315120*(J+4)^5 + 8159428493*(J+4)^4 + 26809891896*(J+4)^3 + 56781337088*(J+4)^2 + 67563769920*(J+4) + 33337839650))*(2*(J+4)*((J+4) - 1*1)*((J+4) - 1*2)*((J+4) - 1*3))=
      (65*(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 17)*(2*J + 19)*(3*J^12 + 360*J^11 + 20260*J^10 + 706000*J^9 + 16934794*J^8 + 293983520*J^7 + 3779113340*J^6 + 36161872400*J^5 + 254974451853*J^4 + 1287986874120*J^3 + 4408132924800*J^2 + 9137667672000*J + 8634167561250))*(2*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)):=by
  have Q:(3*(J+4)^12 + 216*(J+4)^11 + 7588*(J+4)^10 + 170160*(J+4)^9 + 2684554*(J+4)^8 + 31109088*(J+4)^7 + 269126524*(J+4)^6 + 1734315120*(J+4)^5 + 8159428493*(J+4)^4 + 26809891896*(J+4)^3 + 56781337088*(J+4)^2 + 67563769920*(J+4) + 33337839650)=(3*J^12 + 360*J^11 + 20260*J^10 + 706000*J^9 + 16934794*J^8 + 293983520*J^7 + 3779113340*J^6 + 36161872400*J^5 + 254974451853*J^4 + 1287986874120*J^3 + 4408132924800*J^2 + 9137667672000*J + 8634167561250):=by ring
  rw [Q]
  generalize (3*J^12 + 360*J^11 + 20260*J^10 + 706000*J^9 + 16934794*J^8 + 293983520*J^7 + 3779113340*J^6 + 36161872400*J^5 + 254974451853*J^4 + 1287986874120*J^3 + 4408132924800*J^2 + 9137667672000*J + 8634167561250) = X
  ring
#print axioms polynomial18
end AdS4CFT3.MellinOddRRAllOddSixthShellData
