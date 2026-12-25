import AdS4CFT3.MellinOddRRAllOddPolynomialQuotient
import AdS4CFT3.MellinOddRRAllOddBarnesWeights
import AdS4CFT3.MellinOddRROddSevenPoleCancellation
/-!
# Actual surviving RR residue and its positive radial weight at all odd twists

Polynomial division leaves the original cubic evaluated at
the real remaining pole 2k+3. For every higher odd shell
r≥1 its exact polynomial in r−1 and k has positive
coefficients. The signed r=0 case uses the independently
checked original first-odd cancellation. This is enough for
the positive Barnes double summation in every odd shell.
-/
namespace AdS4CFT3.MellinOddRRAllOddNonlocalWeight
open MellinOddRRAllOddPolynomialQuotient (s w F A₃ A₂ A₁ A₀ p)
open MellinOddRRAllOddWeight (weight)
open MellinOddRRAllOddBarnesWeights (W)
open MellinOddRRAllOddSource (doubleT)
noncomputable section

def pole (r k:ℕ):ℚ:=doubleT (s r) (w k)

def P₀ (r:ℕ):ℚ:=F (s r)*(27*A₃ (s r)+9*A₂ (s r)+3*A₁ (s r)+A₀ (s r))
def P₁ (r:ℕ):ℚ:=F (s r)*(98*A₃ (s r)+16*A₂ (s r)+2*A₁ (s r))
def P₂ (r:ℕ):ℚ:=F (s r)*(60*A₃ (s r)+4*A₂ (s r))
def P₃ (r:ℕ):ℚ:=8*F (s r)*A₃ (s r)

theorem pole_falling (r k:ℕ):pole r k=P₀ r+P₁ r*k+P₂ r*(k:ℚ)*(k-1)+P₃ r*(k:ℚ)*(k-1)*(k-2):=by
  unfold pole P₀ P₁ P₂ P₃
  rw [MellinOddRRAllOddPolynomialQuotient.source_coefficients]
  unfold w
  ring

theorem pole_complex (r k:ℕ):(pole r k:ℂ)=p (s r) (w k:ℂ):=by
  unfold pole p
  rw [MellinOddRRAllOddPolynomialQuotient.source_coefficients]
  push_cast;ring

theorem pole_higher_positive (r k:ℕ):0<pole (r+1) k:=by
  have E:pole (r+1) k=
     ((r:ℚ)+2)*(r+3)*(2*r+5)*(2*r+7)/32*
      (320*(k:ℚ)^3*r^2+1184*k^3*r+1116*k^3+320*k^2*r^3+
       2848*k^2*r^2+6884*k^2*r+5112*k^2+608*k*r^3+
       4012*k*r^2+7364*k*r+3897*k+324*r^3+1728*r^2+2403*r+810):=by
    unfold pole
    rw [MellinOddRRAllOddPolynomialQuotient.source_coefficients]
    unfold s w F A₃ A₂ A₁ A₀
    push_cast
    ring
  rw [E]
  positivity

theorem base_pole (k:ℕ):weight 0 k*pole 0 k=
    (945/4:ℚ)*MellinOddRROddSevenPositiveColumns.a 2 k*((k:ℚ)+1/2)^2:=by
  have H:=MellinOddRROddSevenPoleCancellation.weighted_rat k
  unfold MellinOddRROddSevenPoleCancellation.N at H
  unfold pole
  rw [MellinOddRRAllOddPolynomialQuotient.source_coefficients,MellinOddRRAllOddWeight.base]
  unfold s w F A₃ A₂ A₁ A₀
  norm_num
  linear_combination (945/4:ℚ)*H

def residualWeight (r k:ℕ):ℚ:=weight r k*pole r k

theorem nonnegative (r k:ℕ):0≤residualWeight r k:=by
  unfold residualWeight
  cases r with
  | zero=>
    rw [base_pole]
    unfold MellinOddRROddSevenPositiveColumns.a
    positivity
  | succ r=>exact mul_nonneg (MellinOddRRAllOddWeight.nonnegative r k) (pole_higher_positive r k).le

def column (r j k:ℕ):ℚ:=W r (j+1) k*pole r k

theorem column_transport (r j k:ℕ):
    column r j k=residualWeight r k/MellinOddKKCompositionQuadrature.poch ((k:ℚ)+r+4) (j+1):=by
  unfold column residualWeight
  rw [MellinOddRRAllOddBarnesWeights.divide]
  ring

theorem column_nonnegative (r j k:ℕ):0≤column r j k:=by
  rw [column_transport]
  exact div_nonneg (nonnegative r k)
    (MellinOddKKPrimaryAngularNormalization.positive (by positivity) _).le

#print axioms base_pole
#print axioms column_nonnegative
end
end AdS4CFT3.MellinOddRRAllOddNonlocalWeight
