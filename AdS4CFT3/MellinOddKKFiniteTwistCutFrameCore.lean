import AdS4CFT3.MellinOddKKSixthTriangle
import Mathlib.Data.Nat.Factorial.DoubleFactorial
/-!
# Unique independent original finite-twist tree and loop definitions

All definitions and the published normalization are verbatim moved
from MellinOddKKFiniteTwistCutFrame, under the original namespace.
The old module imports this core and retains its historical finite
through-seven arithmetic proofs. New actual high-twist checks can
consume the original formulas without replaying those old checks.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistCutFrame
open Finset
def f (n:ℕ):ℚ:=n.factorial
def h (n:ℕ):ℚ:=(Nat.doubleFactorial (2*n-1):ℚ)/2^n
def gravity (b:ℕ):ℚ:=(-1)^(b+3)*16*2^(2*b+3)*(2*(b:ℚ)+3)^2*h (b+1)/f (b+1)
def contactShell (m:ℕ):ℚ:=(2*(m:ℚ)+4)*2^(2*m+13)*h (m+3)*h (m+5)/h (2*m+5)
def normShell (m:ℕ):ℚ:=45*f m*h (m+1)*f (2*m+5)/(h (m+4)*h (2*m+5)*f (m+4))
def contact (m b:ℕ):ℚ:=(-1)^(b+3)*contactShell m*(2^(2*b+1)/f (2*b+1))*(h (m+b+5)/f (m-b))
def free (m b:ℕ):ℚ:=normShell m*(4^(2*b+1)*(2*(b:ℚ)+2)*(2*b+3)/(f (2*b+4)*f (2*b+6)))*
  (f (m+b+4)*h (m+b+5)/(f (m-b)*h (m-b+1)))
def tree (O:ℕ→ℕ→ℚ) (m b:ℕ):ℚ:=gravity b*O b (m-b)*contact m b/free m b
def charge (m b:ℕ):ℚ:=(2*(b:ℚ)+4)/(2*m+4)
def quartic (s:ℚ):ℚ:=700*s^4-15435*s^3+130070*s^2-495930*s+720846
def poles (m:ℕ) (g:ℕ→ℚ):ℚ:=∑i∈range (m+1),
  (-1:ℚ)^(m-i)*(m.choose i:ℚ)*(h (m+i+5)/h (i+1))*g i
def projected (m:ℕ):ℚ:=poles m (fun i=>quartic (2*(i:ℚ)+7))/poles m (fun _=>1)
def primaryHead (m:ℕ):ℚ:=128*((2*(m:ℚ)+3)-1)/(3*((2*(m:ℚ)+3)+3)*4^(2*m+7))
def loop (m:ℕ):ℚ:=65536/315*h (m+5)*f (m+4)*h (m+3)^4*projected m/
  (f m*h (2*m+5)*h (m+1)*f (2*m+6)*primaryHead m)

/-- Cross-checks of the original alternating inversion, not source
assumptions or evidence for its individual channel summands. -/
def spinZeroForm (m:ℚ):ℚ:=(m+1)*(m+2)^2*(2*m+7)^2*(2*m+9)*(10*m^2+55*m+63)/12
def aggregate (m:ℕ):ℚ:=contactShell m^2/normShell m*(10*(m:ℚ)^2+55*m+63)/224
end AdS4CFT3.MellinOddKKFiniteTwistCutFrame
