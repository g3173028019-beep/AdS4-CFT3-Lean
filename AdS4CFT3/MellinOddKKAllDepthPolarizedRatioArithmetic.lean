import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# Exact scalar algebra of the two physical outer-charge vertex ratios

After the actual q=1 scalar Einstein coefficient and the original
adjacent gravity and contact ratios are attached, the remaining
non-collinearity identity is pure rational arithmetic. This
separate proof does not define any physical vertex or assert its
origin; it keeps the named physical attachment short.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedRatioArithmetic

theorem exact (n:ℕ) (g c:ℚ):
    (g*(2*(n+1)*(2*n+5)*(6*n+19)/(3*(n+2)*(4*n+13)))*
      (-(4*(n:ℚ)+13)/((n+1)*(2*n+3))*c))*(6*(n:ℚ)+15)=
    ((-2*(2*(n:ℚ)+5)^2/((2*n+3)*(n+2))*g)*c)*(6*(n:ℚ)+19):=by
  field_simp (disch:=positivity) <;> ring

#print axioms exact
end AdS4CFT3.MellinOddKKAllDepthPolarizedRatioArithmetic
