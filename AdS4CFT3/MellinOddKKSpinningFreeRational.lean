import AdS4CFT3.MellinOddKKSpinningFreeNorm
import AdS4CFT3.MellinOddKKLeadingWardCrossing
/-!
# At fixed odd twist the generalized-free metric is rational in spin

Although the unreduced input has six J-dependent Gamma functions, the
odd charge and odd physical twist make each relevant numerator and
denominator differ by an integer. Cancelling these gamma chains leaves
three finite rising products, indexed by b, m+1 and m-b rather than
by spin. The formula allows one to unmix the first complete angular
towers without fitting or cutting off their high-spin tails.
-/
namespace AdS4CFT3.MellinOddKKSpinningFreeRational
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularChargeContinuation (rising_pos)
open MellinOddKKLeadingWardCrossing (chain)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKFiniteTwistCutFrame (free)
def lower (m b:ℕ):ℚ:=(m:ℚ)-b+3/2
def middle (m:ℕ):ℚ:=(m:ℚ)+5
def upper (m b:ℕ):ℚ:=(m:ℚ)+b+11/2
def newFactor (m b:ℕ) (j:ℚ):ℚ:=
  (2*j+1)*poch (lower m b+j) b/poch (lower m b) b*
    (poch (middle m+j) (m+1)/poch (middle m) (m+1))*
    (poch (upper m b) (m-b)/poch (upper m b+j) (m-b))
theorem commuted (x:ℚ) (r s:ℕ):poch x r*poch (x+r) s=poch x s*poch (x+s) r:=by
  rw [←chain,←chain,Nat.add_comm r s]
theorem shift {x:ℚ} (pos:0<x) (r s:ℕ):poch (x+r) s=poch x s*poch (x+s) r/poch x r:=by
  exact (eq_div_iff (rising_pos _ pos).ne').2 ((mul_comm ..).trans (commuted x r s))
theorem exactFactor {m b:ℕ} (hb:b≤m) (j:ℕ):factor m b j=newFactor m b j:=by
  let a:=lower m b; let d:=middle m; let e:=upper m b
  have L:0<a:=by have z:(b:ℚ)≤m:=by exact_mod_cast hb
                 dsimp [a,lower];linarith
  have D:0<d:=by dsimp [d,middle];positivity
  have E:0<e:=by dsimp [e,upper];positivity
  have C:coord m b 0=a+b:=by simp [coord,a,lower] <;> ring
  have G:coord m b 1=d+((m+1:ℕ):ℚ):=by simp [coord,d,middle];ring
  have H:coord m b 3=e+((m-b:ℕ):ℚ):=by simp [coord,e,upper,Nat.cast_sub hb];ring
  change (2*(j:ℚ)+1)*poch (coord m b 0) j*poch (coord m b 1) j*poch e j/
    (poch (coord m b 3) j*poch d j*poch a j)=_
  rw [C,G,H,shift L,shift D,shift E]
  unfold newFactor
  change _=(2*(j:ℚ)+1)*poch (a+j) b/poch a b*(poch (d+j) (m+1)/poch d (m+1))*
    (poch e (m-b)/poch (e+j) (m-b))
  field_simp (disch:=first | positivity | apply (rising_pos _ _).ne' <;> positivity) <;>ring
theorem metric {m b:ℕ} (hb:b≤m) (j:ℕ):spin m b j=free m b*newFactor m b j:=by
  rw [spin,exactFactor hb]
#print axioms metric
end AdS4CFT3.MellinOddKKSpinningFreeRational
