import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
import Mathlib.Analysis.Complex.Basic
/-!
# Genuine nonextremal RN ingoing Frobenius coefficient recurrence
In x=1-u the original EF equation is
F(x)y''+(F_x(x)+2s)y'−V_h(x)y=0,
with F=κx+f₂x²+f₃x³+f₄x⁴ and V_h=v₀+v₁x+v₂x².
The regular horizon branch is normalized by y₀=H.
Matching x^{n−1} gives
n(κn+2s)y_n=(v₀−n(n−1)f₂)y_{n−1}
 +(v₁−n(n−2)f₃)y_{n−2}
 +(v₂−n(n−3)f₄)y_{n−3}.
The negative Taylor coefficients are zero. This is the actual
RN transformed radial equation, including the charged potential,
not a prescribed quasinormal determinant.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def hotKappa (a:ℝ):ℝ:=3-a
def hotF₂ (a:ℝ):ℝ:=3*a-3
def hotF₃ (a:ℝ):ℝ:=1-3*a
def hotF₄ (a:ℝ):ℝ:=a
def hotV₀ (a K c:ℝ):ℝ:=K-c+4*a
def hotV₁ (a c:ℝ):ℝ:=c-8*a
def hotV₂ (a:ℝ):ℝ:=4*a

def horizonPoly (a x:ℝ):ℝ:=hotKappa a*x+hotF₂ a*x^2+hotF₃ a*x^3+hotF₄ a*x^4
def horizonPolySlope (a x:ℝ):ℝ:=hotKappa a+2*hotF₂ a*x+3*hotF₃ a*x^2+4*hotF₄ a*x^3
def horizonPotential (a K c x:ℝ):ℝ:=hotV₀ a K c+hotV₁ a c*x+hotV₂ a*x^2

lemma hot_horizon_poly_exact (a x:ℝ):f a (1-x)=horizonPoly a x:=by
  unfold f horizonPoly hotKappa hotF₂ hotF₃ hotF₄
  ring

lemma hot_horizon_slope_exact (a x:ℝ):-fp a (1-x)=horizonPolySlope a x:=by
  unfold fp horizonPolySlope hotKappa hotF₂ hotF₃ hotF₄
  ring

lemma hot_horizon_potential_exact (a K c x:ℝ):V a K c (1-x)=horizonPotential a K c x:=by
  unfold V horizonPotential hotV₀ hotV₁ hotV₂
  ring

def frobDen (a:ℝ) (s:ℂ) (n:ℕ):ℂ:=(n:ℂ)*((hotKappa a:ℂ)*(n:ℂ)+2*s)
def frobA (a K c:ℝ) (n:ℕ):ℂ:=
  (hotV₀ a K c:ℂ)-(n:ℂ)*((n:ℂ)-1)*(hotF₂ a:ℂ)
def frobB (a c:ℝ) (n:ℕ):ℂ:=
  (hotV₁ a c:ℂ)-(n:ℂ)*((n:ℂ)-2)*(hotF₃ a:ℂ)
def frobC (a:ℝ) (n:ℕ):ℂ:=
  (hotV₂ a:ℂ)-(n:ℂ)*((n:ℂ)-3)*(hotF₄ a:ℂ)

/-- Recursion retains the last three Taylor coefficients.
The zero-padded lower indices avoid a spurious saturated
natural-number index at n=1 and n=2. -/
def frobState (a K c:ℝ) (s H:ℂ):ℕ→ℂ × ℂ × ℂ
  | 0 => (H,0,0)
  | n+1 => 
    let z:=frobState a K c s H n
    ((frobA a K c (n+1)*z.1+frobB a c (n+1)*z.2.1+
      frobC a (n+1)*z.2.2)/frobDen a s (n+1),z.1,z.2.1)

def frobCoeff (a K c:ℝ) (s H:ℂ) (n:ℕ):ℂ:=(frobState a K c s H n).1

lemma frobCoeff_zero (a K c:ℝ) (s H:ℂ):frobCoeff a K c s H 0=H:=rfl
lemma frobCoeff_prev (a K c:ℝ) (s H:ℂ) (n:ℕ):
    (frobState a K c s H (n+1)).2.1=frobCoeff a K c s H n:=rfl
lemma frobCoeff_prevprev (a K c:ℝ) (s H:ℂ) (n:ℕ):
    (frobState a K c s H (n+2)).2.2=frobCoeff a K c s H n:=rfl

lemma frobCoeff_first (a K c:ℝ) (s H:ℂ):
    frobCoeff a K c s H 1=(hotV₀ a K c:ℂ)*H/((hotKappa a:ℂ)+2*s):=by
  simp [frobCoeff,frobState,frobA,frobDen]

theorem frobCoeff_recurrence (a K c:ℝ) (s H:ℂ) (n:ℕ)
    (D:frobDen a s (n+3)≠0):
    frobDen a s (n+3)*frobCoeff a K c s H (n+3)=
      frobA a K c (n+3)*frobCoeff a K c s H (n+2)+
      frobB a c (n+3)*frobCoeff a K c s H (n+1)+
      frobC a (n+3)*frobCoeff a K c s H n:=by
  let z:=frobState a K c s H (n+2)
  change frobDen a s (n+3)*
    ((frobA a K c (n+3)*z.1+frobB a c (n+3)*z.2.1+frobC a (n+3)*z.2.2)/
      frobDen a s (n+3))=_
  rw [mul_comm (frobDen a s (n+3)),div_mul_cancel₀ _ D]
  rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
