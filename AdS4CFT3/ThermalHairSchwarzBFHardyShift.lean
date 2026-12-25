import AdS4CFT3.ThermalHairSchwarzBFPositive

/-!
# A uniform Hardy deformation down to the exact throat BF threshold

Let e be the extremal areal radius, 3e²=1, x=r/e and k=μ/e.
Use h=e²/[2r²(r−e)] in the actual BF kinetic form. In scaled
coordinates e²(f/r)h = f/(2x³(x−1)). At λ=1/2, k=−2/3,
the residual potential factors as (x−1)²(11x−2)/(12 x⁶).
Its mass coefficient is strictly positive, as is the angular
coefficient. These identities apply on every nonextremal exterior,
including the negative-mass branch, not only in the near-horizon limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
open Set Filter Real
open scoped Topology

def dimF (k x : ℝ):=x^2/3-1-k/x
def dimFd (k x : ℝ):=2*x/3+k/x^2
def dimH (x : ℝ):=1/(2*x^2*(x-1))
def dimC (k x : ℝ):=dimF k x/(2*x^3*(x-1))
def dimCd (k x : ℝ):=dimFd k x/(2*x^3*(x-1))-dimF k x*(3*x^2*(x-1)+x^3)/(2*(x^3*(x-1))^2)
def dimPot (k lam x : ℝ):=(lam+3/4+9*k/(4*x))/x^3+dimCd k x-dimC k x*dimH x

def floor (x : ℝ):=(x-1)^2*(11*x-2)/(12*x^6)
def massGain (x : ℝ):=
  let y:=x-1
  (9*y^4+18*y^3+19*y^2+12*y+3)/(4*x^6*y^2)

theorem dimF_jet {x : ℝ} (xn : x≠0) (k : ℝ) : HasDerivAt (dimF k) (dimFd k x) x :=by
  have j:=hasDerivAt_id' x
  apply ((((j.fun_pow 2).div_const 3).sub_const 1).fun_sub ((hasDerivAt_const x k).fun_div j xn)).congr_deriv
  dsimp [dimFd];ring

theorem dimC_jet {x : ℝ} (xp : 1<x) (k : ℝ) : HasDerivAt (dimC k) (dimCd k x) x :=by
  have xn:0<x:=zero_lt_one.trans xp;have en:0<x-1:=sub_pos.mpr xp
  have j:=hasDerivAt_id' x
  have d:=(((j.fun_pow 3).const_mul 2).fun_mul (j.sub_const 1))
  apply ((dimF_jet xn.ne' k).fun_div d (by positivity)).congr_deriv
  dsimp [dimCd];field_simp [xn.ne',en.ne'] <;> ring

theorem factorized {x : ℝ} (xp : 1<x) (k lam : ℝ) :
    dimPot k lam x=floor x+(k+2/3)*massGain x+(lam-1/2)/x^3 :=by
  have xn:0<x:=zero_lt_one.trans xp;have en:0<x-1:=sub_pos.mpr xp
  dsimp [dimPot,dimCd,dimC,dimH,dimFd,dimF,floor,massGain]
  field_simp [xn.ne',en.ne'] <;> ring

theorem dim_positive {x k lam : ℝ} (xp : 1<x) (kp : -2/3≤k) (lp : 1/2≤lam) :
    0<dimPot k lam x :=by
  have xn:0<x:=zero_lt_one.trans xp;have en:0<x-1:=sub_pos.mpr xp
  have A:0<floor x:=by
    unfold floor
    have t:0<11*x-2:=by linarith
    positivity
  have B:0<massGain x:=by unfold massGain;positivity
  rw [factorized xp]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg A (mul_nonneg (by linarith) B.le))
    (div_nonneg (sub_nonneg.mpr lp) (pow_nonneg xn.le _))

theorem mass_from_edge {R e : ℝ} (ep : 0<e) (crit : 3*e^2=1) :
    mass R/e+2/3=(R-e)^2*(R+2*e)/e :=by
  dsimp [mass];field_simp [ep.ne']
  linear_combination (norm:=ring) (3*R-2*e)*crit

theorem scale_speed {e : ℝ} (ep : 0<e) (crit : 3*e^2=1) (R r : ℝ) :
    f R r=dimF (mass R/e) (r/e) :=by
  have k:e^2=1/3:=by linarith
  dsimp [f,dimF]
  rw [div_pow,k,div_div_div_cancel_right₀ ep.ne']
  ring

def coeff (e R r : ℝ):=dimC (mass R/e) (r/e)/e^2
def coeffD (e R r : ℝ):=dimCd (mass R/e) (r/e)/e^3
def corrected (e R lam r : ℝ):=dimPot (mass R/e) lam (r/e)/e^3

theorem coefficients_jet {e r : ℝ} (ep : 0<e) (er : e<r) (R : ℝ) :
    HasDerivAt (coeff e R) (coeffD e R r) r :=by
  have x:1<r/e:=(one_lt_div ep).mpr er
  apply (((dimC_jet x (mass R/e)).comp r ((hasDerivAt_id' r).div_const e)).div_const (e^2)).congr_deriv
  dsimp [coeffD];ring

theorem corrected_positive {e R lam r : ℝ} (ep : 0<e) (crit : 3*e^2=1) (hot : e<R)
    (er : R<r) (lp : 1/2≤lam) : 0<corrected e R lam r :=by
  have m:=mass_from_edge (R:=R) ep crit
  have p:0≤(R-e)^2*(R+2*e)/e:=by have :0<R:=ep.trans hot;positivity
  have kp: -2/3≤mass R/e:=by linarith
  exact div_pos (dim_positive ((one_lt_div ep).mpr (hot.trans er)) kp lp) (pow_pos ep _)

theorem physical_deformation {e R r : ℝ} (ep : 0<e) (crit : 3*e^2=1) (er : e<r) (fnz : f R r≠0) (lam : ℝ) :
    effective R lam r/r^3+coeffD e R r-(r/f R r)*(coeff e R r)^2=corrected e R lam r :=by
  let x:=r/e;let k:=mass R/e
  have rr:0<r:=ep.trans er;have xp:1<x:=(one_lt_div ep).mpr er
  have xn:0<x:=zero_lt_one.trans xp;have en:0<x-1:=sub_pos.mpr xp
  have b:r=e*x:=by dsimp [x];field_simp [ep.ne']
  have m:mass R=e*k:=by dsimp [k];field_simp [ep.ne']
  have sf:f R r=dimF k x:=scale_speed ep crit R r;have n:dimF k x≠0:=sf ▸ fnz
  have d:effective R lam r=lam+3/4+9*k/(4*x):=by dsimp only [effective];rw [b,m];field_simp [ep.ne',xn.ne'] <;> ring
  change effective R lam r/r^3+dimCd k x/e^3-(r/f R r)*(dimC k x/e^2)^2=dimPot k lam x/e^3
  rw [d,sf,b];dsimp [dimPot,dimC,dimH]
  field_simp [xn.ne',ep.ne',en.ne',n] <;> ring

#print axioms corrected_positive
#print axioms physical_deformation
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
