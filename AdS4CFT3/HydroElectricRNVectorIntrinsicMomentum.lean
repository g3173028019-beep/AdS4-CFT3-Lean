import AdS4CFT3.HydroElectricRNVectorMomentumCutoff
/-!
# Intrinsic curvature contributes no mixed vector momentum counterterm

On a fixed cutoff the driven affine vector patch is the 2D (t,x)
metric [−U+Gx,C+Vt; C+Vt,r²] times a flat spectator direction.
Its mixed intrinsic Einstein tensor Gᵗₓ vanishes *exactly*. The
calculation below uses the actual inverse derivatives and coordinate
Ricci components, not merely the absence of a first-gradient invariant.
-/
noncomputable section
set_option maxHeartbeats 630000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum.Intrinsic
abbrev B:=Fin 3

def den (r U C:ℝ):ℝ:=U+C^2/r^2
def dden (r C u c:ℝ):ℝ:=u+2*C*c/r^2
def gi (r U C:ℝ) (i j:B):ℝ:=
  let d:=den r U C
  if i=0 ∧ j=0 then -1/d else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then C/(r^2*d)
  else if i=1 ∧ j=1 then U/(r^2*d) else if i=2 ∧ j=2 then 1/r^2 else 0
def invJet (r U C u c:ℝ) (i j:B):ℝ:=
  let d:=den r U C;let p:=dden r C u c
  if i=0 ∧ j=0 then p/d^2 else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then (c*d-C*p)/(r^2*d^2)
  else if i=1 ∧ j=1 then (u*d-U*p)/(r^2*d^2) else 0

theorem induced_entries (r U C:ℝ) (i j:B):
    gi r U C i j=intrinsicInv r U C 1 i j := by
  fin_cases i <;>fin_cases j <;>norm_num [gi,intrinsicInv,den,eff]

theorem actual_inverse_derivative {r U C:ℝ} (rp:0<r) (d:den r U C≠0) (u c:ℝ) (i j:B):
    HasDerivAt (fun z=>gi r (U+z*u) (C+z*c) i j) (invJet r U C u c i j) 0:=by
  have X:=hasDerivAt_id' (0:ℝ)
  have Y:HasDerivAt (fun z:ℝ=>U+z*u) u 0:=by apply ((X.mul_const u).const_add U).congr_deriv;ring
  have Z:HasDerivAt (fun z:ℝ=>C+z*c) c 0:=by apply ((X.mul_const c).const_add C).congr_deriv;ring
  have D:HasDerivAt (fun z:ℝ=>den r (U+z*u) (C+z*c)) (dden r C u c) 0:=by
    apply (Y.fun_add ((Z.fun_pow 2).div_const (r^2))).congr_deriv;unfold dden;simp <;>ring
  have D' : den r (U+0*u) (C+0*c)≠0:=by simpa using d
  have n:r^2*den r (U+0*u) (C+0*c)≠0:=mul_ne_zero (pow_ne_zero 2 rp.ne') D'
  have P:HasDerivAt (fun z:ℝ=> -1/den r (U+z*u) (C+z*c))
      (dden r C u c/(den r U C)^2) 0:=by
    apply ((hasDerivAt_const (0:ℝ) (-1:ℝ)).fun_div D D').congr_deriv;simp <;>ring
  have Q:=Z.fun_div (D.const_mul (r^2)) n
  have R:=Y.fun_div (D.const_mul (r^2)) n
  fin_cases i <;>fin_cases j <;>norm_num [gi,invJet] <;>
    first | exact P | exact hasDerivAt_const _ _ | apply Q.congr_deriv;simp;field_simp [rp.ne',d] <;>ring | apply R.congr_deriv;simp;field_simp [rp.ne',d] <;>ring

def lu (G:ℝ) (a:B):ℝ:=if a=1 then -G else 0
def lc (V:ℝ) (a:B):ℝ:=if a=0 then V else 0
def metricSlope (G V:ℝ) (a i j:B):ℝ:=
  if i=0 ∧ j=0 then -lu G a else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then lc V a else 0
def lower (G V:ℝ) (k i j:B):ℝ:=
  (metricSlope G V i k j+metricSlope G V j k i-metricSlope G V k i j)/2
def symbol (r U C G V:ℝ) (k i j:B):ℝ:=∑l,gi r U C k l*lower G V l i j
def dsymbol (r U C G V:ℝ) (a k i j:B):ℝ:=
  ∑l,invJet r U C (lu G a) (lc V a) k l*lower G V l i j

theorem coordinate_symbol_deriv {r U C:ℝ} (rp:0<r) (d:den r U C≠0) (G V:ℝ) (a k i j:B):
    HasDerivAt (fun z=>symbol r (U+z*lu G a) (C+z*lc V a) G V k i j)
      (dsymbol r U C G V a k i j) 0:=by
  apply HasDerivAt.fun_sum;intro l _
  exact (actual_inverse_derivative rp d _ _ k l).mul_const (lower G V l i j)

def ricci (r U C G V:ℝ) (i j:B):ℝ:=
  let s:=symbol r U C G V;let d:=dsymbol r U C G V
  ∑k,(d k k i j-d j k i k+(∑l,(s k i j*s l k l-s k i l*s l j k)))
def mixed (r U C G V:ℝ):ℝ:=∑i,gi r U C 0 i*ricci r U C G V i 1

theorem exact_zero {r U:ℝ} (rp:0<r) (up:0<U) (C G V:ℝ):
    mixed r U C G V=0:=by
  have d:0<den r U C:=by unfold den;positivity
  norm_num [mixed,ricci,dsymbol,symbol,lower,metricSlope,lu,lc,gi,invJet,dden,Fin.sum_univ_three]
  field_simp [rp.ne',d.ne'];unfold den;field_simp [rp.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum.Intrinsic
