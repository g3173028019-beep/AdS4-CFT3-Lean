import AdS4CFT3.MellinOddRRAllOddBarnesColumnGamma
/-!
# Actual all-odd RR Barnes-mode polynomial in an ascending basis

The source cubic evaluated at the remaining pole combines
with its exact factorial moments to a single degree-three
polynomial in the outer Barnes index. Its coefficients in
the (j+1)_i basis are explicit and positive above r=0.
For r=1 its additional factor cancels the final half
Gamma denominator exactly; r=0 has the previous two-factor
cancellation.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesModePolynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesColumnGamma (poly)
open MellinOddRRAllOddNonlocalWeight (P₀ P₁ P₂ P₃)
open MellinOddRRAllOddPolynomialQuotient (s F A₃ A₂ A₁ A₀)
noncomputable section

def pref (r:ℕ):ℚ:=3*((r:ℚ)+1)*(r+2)*(2*r-1)*(2*r+1)*(2*r+3)*(2*r+5)/512

def C (r:ℕ):ℕ→ℚ
  | 0=>35*(2*(r:ℚ)+3)*(80*r^2+136*r+63)
  | 1=>20*(80*(r:ℚ)^3+712*r^2+945*r+378)
  | 2=>4*(464*(r:ℚ)^2+1966*r+945)
  | 3=>144*(3*(r:ℚ)+7)
  | _=>0

theorem actual (r j:ℕ):poly r j=pref r*
    (C r 0+C r 1*poch ((j:ℚ)+1) 1+C r 2*poch ((j:ℚ)+1) 2+C r 3*poch ((j:ℚ)+1) 3):=by
  unfold poly pref C P₀ P₁ P₂ P₃ s F A₃ A₂ A₁ A₀
  norm_num only [poch]
  ring

theorem r_one (j:ℕ):poly 1 j=(42525/128:ℚ)*((j:ℚ)+9/2)*
    (155+126*poch ((j:ℚ)+1) 1+16*poch ((j:ℚ)+1) 2):=by
  rw [actual]
  unfold pref C
  norm_num [poch]
  ring

theorem r_zero (j:ℕ):poly 0 j=-(2835/64:ℚ)*((j:ℚ)+7/2)*(j+9/2)*(4*j+7):=by
  rw [actual]
  unfold pref C
  norm_num [poch]
  ring

#print axioms actual
#print axioms r_one
#print axioms r_zero
end
end AdS4CFT3.MellinOddRRAllOddBarnesModePolynomial
