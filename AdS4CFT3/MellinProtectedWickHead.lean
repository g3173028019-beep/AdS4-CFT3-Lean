import Mathlib.Tactic
/-!
# Absolute stress-correlator short-block heads from disconnected Wick contractions

The generalized-free normalized scalar Wick answer is
1 + U σ² + U τ²/V. At V=1 the rank-four coefficient is σ²+τ².
The SO(8) harmonics are those of ACR, 2207.11138v3, (2.7);
the leading identical-charge protected OPE squares are 16/3 and
32/3 in (22ppc). Neither the interacting bulk polynomial nor its
localization coefficient enters the block normalization. All external
dimension differences vanish in 22pp, even for nonidentical p.
-/
namespace AdS4CFT3.MellinProtectedWickHead

def plus (s t:ℚ):ℚ:=s^2+t^2+4*s*t-(2/3)*(s+t)+1/15
def two (s t:ℚ):ℚ:=s^2+t^2-2*s*t-(1/3)*(s+t)+1/21
def antisym (s t:ℚ):ℚ:=s^2-t^2-(2/5)*(s-t)
def lower (s t:ℚ):ℚ:=s+t-1/4
def wick (s t:ℚ):ℚ:=s^2+t^2

theorem branching (s t:ℚ):
    wick s t=(1/3)*plus s t+(2/3)*two s t+(4/9)*lower s t+2/35:=by
  unfold wick plus two lower;ring

/-- Leading coefficients: the higher-channel antisymmetric and
lower-degree tails cannot change the [0040] or [0200] head. -/
theorem unique {A B C L R K:ℚ}
    (H:∀s t:ℚ,wick s t=A*plus s t+B*two s t+C*antisym s t+L*s+R*t+K):
    A=1/3 ∧ B=2/3 ∧ C=0:=by
  have h00:=H 0 0
  have h10:=H 1 0
  have hm10:=H (-1) 0
  have h01:=H 0 1
  have h0m1:=H 0 (-1)
  have h11:=H 1 1
  norm_num [wick,plus,two,antisym] at *
  constructor
  · linarith
  constructor <;> linarith

/-- Conversion multiplies the primary head of each normalized
dimension-two scalar R-harmonic by sixteen, with no sign freedom. -/
theorem calibrate (a b:ℚ)
    (p:(16/3)*a=1/3) (t:(32/3)*b=2/3):a=1/16 ∧ b=1/16:=by
  constructor <;> linarith

theorem actual_calibration {a b c l r k:ℚ}
    (free:∀s t:ℚ,wick s t=(16/3)*a*plus s t+(32/3)*b*two s t+
      c*antisym s t+l*s+r*t+k):a=1/16 ∧ b=1/16:=
  calibrate a b (unique free).1 (unique free).2.1

theorem scalar_polarization (s t w:ℚ):
    s^2+w*t^2 =
    ((1+w)/6)*plus s t+((1+w)/3)*two s t+((1-w)/2)*antisym s t+
      ((1+w)*2/9)*(s+t)+((1-w)/5)*(s-t)-(17*(1+w)/630):=by
  unfold plus two antisym;ring

#print axioms actual_calibration
end AdS4CFT3.MellinProtectedWickHead
