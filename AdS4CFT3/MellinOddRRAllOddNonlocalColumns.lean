import AdS4CFT3.MellinOddRRAllOddNonlocalWeight
import AdS4CFT3.MellinOddRRAllOddBarnesMoments
/-!
# Every positive RR nonlocal Barnes column has an exact analytic sum

The original double-pole numerator is cubic. Combine
its four falling-factorial coefficients with the exact
all-twist, all-depth shifted Gauss sums. This evaluates
every original radial KK sum at every angular Barnes mode.
-/
namespace AdS4CFT3.MellinOddRRAllOddNonlocalColumns
open Real
open MellinOddRRAllOddBarnesWeights (W)
open MellinOddRRAllOddBarnesGauss (S)
open MellinOddRRAllOddBarnesMomentFactors (S₁ S₂ S₃)
open MellinOddRRAllOddNonlocalWeight (pole column P₀ P₁ P₂ P₃)
noncomputable section

def value (r j:ℕ):ℚ:=P₀ r*S r (j+1)+P₁ r*S₁ r (j+1)+P₂ r*S₂ r (j+1)+P₃ r*S₃ r (j+1)

theorem summed (r j:ℕ):
    HasSum (fun k:ℕ=>(column r j k:ℝ)) ((value r j:ℝ)/π):=by
  have H0:=(MellinOddRRAllOddBarnesGauss.summed r (j+1)).mul_left (P₀ r:ℝ)
  have H1:=(MellinOddRRAllOddBarnesMoments.summed1 r (j+1)).mul_left (P₁ r:ℝ)
  have H2:=(MellinOddRRAllOddBarnesMoments.summed2 r (j+1)).mul_left (P₂ r:ℝ)
  have H3:=(MellinOddRRAllOddBarnesMoments.summed3 r j).mul_left (P₃ r:ℝ)
  have H:=((H0.add H1).add H2).add H3
  have E:(P₀ r:ℝ)*((S r (j+1):ℝ)/π)+(P₁ r:ℝ)*((S₁ r (j+1):ℝ)/π)+
      (P₂ r:ℝ)*((S₂ r (j+1):ℝ)/π)+(P₃ r:ℝ)*((S₃ r (j+1):ℝ)/π)=(value r j:ℝ)/π:=by
    unfold value;push_cast;ring
  rw [E] at H
  apply H.congr_fun
  intro k
  unfold column
  rw [MellinOddRRAllOddNonlocalWeight.pole_falling]
  push_cast;ring

#print axioms summed
end
end AdS4CFT3.MellinOddRRAllOddNonlocalColumns
