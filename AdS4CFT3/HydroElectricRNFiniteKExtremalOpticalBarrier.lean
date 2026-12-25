import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalMaximumPrinciple
/-!
# Quantitative global optical comparison barriers

The static normalization F₀=1−u has L_r F₀=2r.
Choose h=u−u²/2; on the whole compact exterior
f+12u²h≥1/4 and (2r−f')h'≥0. Thus F₀+8r h is an
actual supersolution of the Euclidean extremal optical
equation for every r>0, and the precise horizon
inequalities hold with the genuine regular Robin sign.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def opticalBarrier (u:ℝ):ℝ:=u-u^2/2
def opticalBarrierD (u:ℝ):ℝ:=1-u
def opticalBarrierDD (_:ℝ):ℝ:= -1
def opticalStaticReal (u:ℝ):ℝ:=1-u
def opticalStaticRealD (_:ℝ):ℝ:= -1
def opticalStaticRealDD (_:ℝ):ℝ:=0
def opticalUpper (r u:ℝ):ℝ:=opticalStaticReal u+8*r*opticalBarrier u
def opticalUpperD (r u:ℝ):ℝ:=opticalStaticRealD u+8*r*opticalBarrierD u
def opticalUpperDD (r u:ℝ):ℝ:=opticalStaticRealDD u+8*r*opticalBarrierDD u

lemma optical_barrier_deriv (u:ℝ):HasDerivAt opticalBarrier (opticalBarrierD u) u:=by
  apply (((hasDerivAt_id' u).fun_sub (((hasDerivAt_id' u).fun_pow 2).div_const 2))).congr_deriv
  unfold opticalBarrierD
  norm_num <;>ring
lemma optical_barrier_second (u:ℝ):HasDerivAt opticalBarrierD (opticalBarrierDD u) u:=by
  exact (((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u))).congr_deriv (by norm_num [opticalBarrierDD])
lemma optical_static_real_deriv (u:ℝ):HasDerivAt opticalStaticReal (opticalStaticRealD u) u:=by
  exact (((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u))).congr_deriv (by norm_num [opticalStaticRealD])
lemma optical_static_real_second (u:ℝ):HasDerivAt opticalStaticRealD (opticalStaticRealDD u) u:=
  hasDerivAt_const u (-1)
lemma optical_upper_deriv (r u:ℝ):HasDerivAt (opticalUpper r) (opticalUpperD r u) u:=
  (optical_static_real_deriv u).fun_add ((optical_barrier_deriv u).const_mul (8*r))
lemma optical_upper_second (r u:ℝ):HasDerivAt (opticalUpperD r) (opticalUpperDD r u) u:=
  (optical_static_real_second u).fun_add ((optical_barrier_second u).const_mul (8*r))

lemma optical_static_op (r u:ℝ):
    euclideanOpticalOp r opticalStaticReal opticalStaticRealD opticalStaticRealDD u=2*r:=by
  unfold euclideanOpticalOp opticalStaticReal opticalStaticRealD opticalStaticRealDD f fp
  ring

lemma optical_barrier_coercive {u:ℝ} (U:u∈Icc 0 1):
    (1:ℝ)/4≤f 3 u+12*u^2*opticalBarrier u:=by
  have h:0≤opticalBarrier u:=by
    unfold opticalBarrier
    nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]
  have F:f 3 u=(1-u)^2*(1+2*u+3*u^2):=by unfold f;ring
  have f0:0≤f 3 u:=by rw [F];positivity [U.1]
  by_cases L:u≤1/2
  · have A:(1:ℝ)/4≤(1-u)^2:=by nlinarith [mul_nonneg (show 0≤1-u-1/2 by linarith) (show 0≤1-u+1/2 by linarith)]
    have B:(1-u)^2≤f 3 u:=by
      rw [F]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg u,U.1])
    linarith [mul_nonneg (show 0≤12*u^2 by positivity) h]
  · have u2:1/2≤u:=le_of_not_ge L
    have A:(1:ℝ)/4≤u^2:=by nlinarith [mul_nonneg (show 0≤u-1/2 by linarith) (show 0≤u+1/2 by linarith)]
    have B:(1:ℝ)/4≤opticalBarrier u:=by
      unfold opticalBarrier
      nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]
    have C:(3:ℝ)/4≤12*u^2*opticalBarrier u:=by
      have D:=mul_le_mul A B (by norm_num:0≤(1:ℝ)/4) (sq_nonneg u)
      nlinarith only [D]
    linarith

lemma optical_fp_nonpos {u:ℝ} (U:u∈Icc 0 1):fp 3 u≤0:=by
  unfold fp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (sub_nonpos.mpr U.2)]

lemma optical_barrier_op_bound {r u:ℝ} (r0:0≤r) (U:u∈Icc 0 1):
    euclideanOpticalOp r opticalBarrier opticalBarrierD opticalBarrierDD u≤ -(1:ℝ)/4:=by
  have H:=optical_barrier_coercive U
  have A:=mul_nonneg (show 0≤2*r-fp 3 u by linarith [optical_fp_nonpos U]) (sub_nonneg.mpr U.2)
  unfold euclideanOpticalOp opticalBarrierD opticalBarrierDD
  nlinarith only [H,A]

lemma optical_upper_op_nonpos {r u:ℝ} (r0:0≤r) (U:u∈Icc 0 1):
    euclideanOpticalOp r (opticalUpper r) (opticalUpperD r) (opticalUpperDD r) u≤0:=by
  have H:=mul_le_mul_of_nonneg_left (optical_barrier_op_bound r0 U) (show 0≤8*r by positivity)
  have E:euclideanOpticalOp r (opticalUpper r) (opticalUpperD r) (opticalUpperDD r) u=
      euclideanOpticalOp r opticalStaticReal opticalStaticRealD opticalStaticRealDD u+
      8*r*euclideanOpticalOp r opticalBarrier opticalBarrierD opticalBarrierDD u:=by
    unfold euclideanOpticalOp opticalUpper opticalUpperD opticalUpperDD
    ring
  rw [E,optical_static_op]
  linarith

lemma optical_static_horizon_inequality (r:ℝ):
    2*r*opticalStaticRealD 1+12*opticalStaticReal 1= -2*r:=by norm_num [opticalStaticReal,opticalStaticRealD] <;>ring
lemma optical_upper_horizon_inequality (r:ℝ):
    2*r*opticalUpperD r 1+12*opticalUpper r 1=46*r:=by
  norm_num [opticalUpperD,opticalUpper,opticalStaticRealD,opticalStaticReal,opticalBarrier,opticalBarrierD] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
