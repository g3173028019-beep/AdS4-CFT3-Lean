import AdS4CFT3.MellinEinsteinMoments
import Mathlib.Analysis.Calculus.SmoothSeries
/-! # Differentiating the actual tree-level harmonic continuation
In the direction (τ,ℓ)=(2−s,j+s), the combination τ+ℓ is fixed.
The only non-rational derivative is that of H_{j+s}, computed by a locally
uniform derivative series and the Basel tail, not stipulated at each spin. -/
namespace AdS4CFT3.MellinEinsteinTree
open Real Finset Filter Set MellinInversionZeta
open scoped Topology
noncomputable section
def s4 (j:ℕ):ℚ:=1/((j:ℚ)+1)+1/(j+2)+1/(j+3)+1/(j+4)
def z (j:ℕ):ℚ:=18+10*(j:ℚ)+2*(j:ℚ)^2
def e (j n:ℕ)(s:ℝ):=1/((n:ℝ)+j+1+s)-1/((n:ℝ)+j+1)
def d (j n:ℕ)(s:ℝ):= -(1/((n:ℝ)+j+1+s)^2)
def Hdiff (j:ℕ)(s:ℝ):=(s4 j:ℝ)+∑'n,e j n s
theorem at0 (j:ℕ):Hdiff j 0=(s4 j:ℝ):=by simp [Hdiff,e]
theorem derivH (j:ℕ):HasDerivAt (Hdiff j) ((H j:ℝ)-π^2/6) 0:=by
  let I:=Ioo (-1/2:ℝ) (1/2)
  have h0:0∈I:=by dsimp [I];constructor <;>norm_num
  have dj (n:ℕ)(s:ℝ)(hs:s∈I):HasDerivAt (e j n) (d j n s) s:=by
    have p:0<(n:ℝ)+j+1+s:=by
      have h:(-1:ℝ)/2<s:=hs.1
      linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]
    have dx:=(((hasDerivAt_id s).const_add ((n:ℝ)+j+1)).inv p.ne').sub_const (1/((n:ℝ)+j+1))
    convert! dx using 1
    · funext x;simp [e,one_div]
    · unfold d;simp only [id_eq];ring
  have major (n:ℕ)(s:ℝ)(hs:s∈I):‖d j n s‖≤4*zeta (n+1):=by
    have hs':(-1:ℝ)/2<s:=hs.1
    have j0:0≤(j:ℝ):=Nat.cast_nonneg j;have n0:0≤(n:ℝ):=Nat.cast_nonneg n
    have u:0<(n:ℝ)+j+1+s:=by linarith
    have b:(n:ℝ)+1≤2*((n:ℝ)+j+1+s):=by linarith
    have b':=((sq_le_sq₀ (by positivity:(0:ℝ)≤n+1) (by positivity)).2 b)
    unfold d zeta;rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)];push_cast
    field_simp <;>nlinarith
  have zs:Summable (fun n=>4*zeta (n+1)):=((tail 0).summable.mul_left 4)
  have Hs:=hasDerivAt_tsum_of_isPreconnected (t:=I) zs isOpen_Ioo (convex_Ioo _ _).isPreconnected dj major
    h0 (by simp [e]) h0
  have jo:∑'n,d j n 0=(H j:ℝ)-π^2/6:=by
    have c:=(tail j).neg.tsum_eq
    convert! c using 1
    · apply tsum_congr;intro n;unfold d zeta;push_cast;ring
    · ring
  rw [jo] at Hs;exact Hs.const_add (s4 j:ℝ)
/-- π²-stripped analytic tree shift for general twist and spin. -/
def bare (t x h:ℝ):ℝ:= -64*(-(2+t)*(3+2*x+t)+(4+6*x+2*x^2+5*t+2*x*t+t^2)*h)
def path (j:ℕ)(s:ℝ):=bare (2-s) (j+s) (Hdiff j s)
def g (j:ℕ):ℚ:=MellinTwistFourOPE.long₂ j
theorem base (j:ℕ):path j 0=(g j:ℝ):=by
  unfold path bare g MellinTwistFourOPE.long₂;rw [at0];unfold s4;push_cast;field_simp <;>ring
def rational (j:ℕ):ℚ:=(2*(j:ℚ)+1)*(1+s4 j)+z j*H j
theorem measured (j:ℕ):HasDerivAt (path j) (-64*(rational j:ℝ)+(64/6)*(z j:ℝ)*π^2) 0:=by
  let a:ℝ:=2*(j:ℝ)+1
  let w (s:ℝ):=a*s+s^2
  have dw:HasDerivAt w a 0:=by convert! ((hasDerivAt_id (0:ℝ)).const_mul a).add (hasDerivAt_pow 2 (0:ℝ)) using 1;simp
  have ee:path j=fun s=>(-64)*(-4*(2*(j:ℝ)+5)+w s+((z j:ℝ)+w s)*Hdiff j s):=by
    funext s;unfold path bare z w a;push_cast;ring
  rw [ee]
  have h:=((dw.const_add (-4*(2*(j:ℝ)+5))).add ((dw.const_add (z j:ℝ)).mul (derivH j))).const_mul (-64)
  convert! h using 1;unfold rational w a;rw [at0];push_cast;ring
#print axioms derivH
#print axioms measured
end
end AdS4CFT3.MellinEinsteinTree
