import AdS4CFT3.MellinOddRRAllOddSource
/-!
# The true all-odd RR polynomial division and Bose pair

The literal double source is a cubic in the crossed
variable. The exact quotient under division by its
actual remaining pole t=2k+3 has a quadratic polynomial
Bose pair expressed in the three falling-factorial moments.
All s dependence is retained, not evaluated on a finite grid.
-/
namespace AdS4CFT3.MellinOddRRAllOddPolynomialQuotient
open MellinOddRRAllOddSource
noncomputable section

def s (r:ℕ):ℚ:=7+2*r
def F (s:ℚ):ℚ:=(s-5)*(s-4)*(s-3)*(s-2)/256
def A₃ (s:ℚ):ℚ:=20*s^2-212*s+567
def A₂ (s:ℚ):ℚ:=20*s^3-364*s^2+2081*s-3780
def A₁ (s:ℚ):ℚ:= -44*s^3+595*s^2-2666*s+3969
def A₀ (s:ℚ):ℚ:=33*s^3-372*s^2+1527*s-2268
def z (s:ℚ):ℚ:=4-s
def w (k:ℕ):ℚ:=2*k+3

theorem source_coefficients (s t:ℚ):
    doubleT s t=F s*(A₃ s*t^3+A₂ s*t^2+A₁ s*t+A₀ s):=by
  rw [doubleT_exact]
  unfold F A₃ A₂ A₁ A₀
  ring

def p (s:ℚ) (t:ℂ):ℂ:=(F s:ℂ)*((A₃ s:ℂ)*t^3+(A₂ s:ℂ)*t^2+(A₁ s:ℂ)*t+(A₀ s:ℂ))
def actualT (s:ℚ) (t:ℂ):ℂ:=
  (MellinOddRRAllOddDoubleTGroup0Degree0.value s:ℂ)+
  (MellinOddRRAllOddDoubleTGroup0Degree1.value s:ℂ)*t+
  (MellinOddRRAllOddDoubleTGroup0Degree2.value s:ℂ)*t^2+
  (MellinOddRRAllOddDoubleTGroup0Degree3.value s:ℂ)*t^3
def actualU (s:ℚ) (t:ℂ):ℂ:=
  (MellinOddRRAllOddDoubleUGroup0Degree0.value s:ℂ)+
  (MellinOddRRAllOddDoubleUGroup0Degree1.value s:ℂ)*t+
  (MellinOddRRAllOddDoubleUGroup0Degree2.value s:ℂ)*t^2+
  (MellinOddRRAllOddDoubleUGroup0Degree3.value s:ℂ)*t^3
def actualSingle (s:ℚ) (t:ℂ):ℂ:=
  (single0 s:ℂ)+(single1 s:ℂ)*t+(single2 s:ℂ)*t^2

theorem actual_T (s:ℚ) (t:ℂ):actualT s t=p s t:=by
  unfold actualT p F A₃ A₂ A₁ A₀
  rw [MellinOddRRAllOddDoubleTGroup0Degree0.actual,MellinOddRRAllOddDoubleTGroup0Degree1.actual,
    MellinOddRRAllOddDoubleTGroup0Degree2.actual,MellinOddRRAllOddDoubleTGroup0Degree3.actual]
  push_cast;ring

theorem actual_U (s:ℚ) (t:ℂ):actualU s t=p s ((z s:ℂ)-t):=by
  unfold actualU p F A₃ A₂ A₁ A₀ z
  rw [MellinOddRRAllOddDoubleUGroup0Degree0.actual,MellinOddRRAllOddDoubleUGroup0Degree1.actual,
    MellinOddRRAllOddDoubleUGroup0Degree2.actual,MellinOddRRAllOddDoubleUGroup0Degree3.actual]
  push_cast;ring

def quotient (s:ℚ) (t:ℂ) (k:ℕ):ℂ:=(F s:ℂ)*
  ((A₃ s:ℂ)*(t^2+(w k:ℂ)*t+(w k:ℂ)^2)+(A₂ s:ℂ)*(t+w k)+(A₁ s:ℂ))

theorem divide (s:ℚ) (t:ℂ) (k:ℕ):
    p s t=p s (w k:ℂ)+(t-(w k:ℂ))*quotient s t k:=by
  unfold p quotient
  ring

def C₀₀ (s:ℚ):ℚ:=F s*(A₃ s*(z s^2+3*z s+18)+A₂ s*(z s+6)+2*A₁ s)
def C₀₁ (s:ℚ):ℚ:=F s*A₃ s*(-2*z s)
def C₀₂ (s:ℚ):ℚ:=F s*A₃ s*2
def C₀ (s:ℚ) (t:ℂ):ℂ:=(C₀₀ s:ℂ)+(C₀₁ s:ℂ)*t+(C₀₂ s:ℂ)*t^2
def C₁ (s:ℚ):ℚ:=F s*(A₃ s*(2*z s+32)+4*A₂ s)
def C₂ (s:ℚ):ℚ:=8*F s*A₃ s

theorem pair (s:ℚ) (t:ℂ) (k:ℕ):
    quotient s t k+quotient s ((z s:ℂ)-t) k=
      C₀ s t+(C₁ s:ℂ)*k+(C₂ s:ℂ)*(k:ℂ)*(k-1):=by
  unfold quotient C₀ C₀₀ C₀₁ C₀₂ C₁ C₂ w
  push_cast
  ring

#print axioms actual_T
#print axioms actual_U
#print axioms pair
end
end AdS4CFT3.MellinOddRRAllOddPolynomialQuotient
