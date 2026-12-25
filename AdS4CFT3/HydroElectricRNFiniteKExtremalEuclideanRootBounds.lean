import AdS4CFT3.HydroElectricRNFiniteKExtremalShiftedDeformedCompare
/-!
# Global positive bounded Euclidean waves and static slope bound

The nonsingular comparison works for both eigenpotentials.
The explicit supersolution 1+A u dominates every true unit
source field (even when the raw potential changes sign).
For the static decaying field, exact deformed flux
J=f(uX'−X) has nonnegative derivative and zero IR endpoint,
hence X'≤X/u. Together with true regular UV slope this gives
a finite global upper bound on X', without assuming the
small-power branch has a bounded absolute derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

def EuclideanBarrierA (K c:ℝ):ℝ:=max 0 c/shiftedGap K c
def EuclideanBarrier (K c:ℝ) (u:ℝ):ℝ:=1+EuclideanBarrierA K c*u

lemma euclidean_barrierA_nonneg {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):0≤EuclideanBarrierA K c:=by
  unfold EuclideanBarrierA;positivity [shifted_gap_positive K0 rt]

lemma euclidean_barrier_op {K c r u:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (r0:0≤r) (U:u∈Icc 0 1):
    RNRealOp K c r (EuclideanBarrier K c) (fun _=>EuclideanBarrierA K c) (fun _=>0) u≤0:=by
  let q:=shiftedGap K c
  let A:=EuclideanBarrierA K c
  have q0:0<q:=shifted_gap_positive K0 rt
  have A0:0≤A:=euclidean_barrierA_nonneg K0 rt
  have Aq:A*q=max 0 c:=by
    change max 0 c/q*q=max 0 c
    field_simp [q0.ne']
  have Vb:q≤Vdef 3 K c u:=(robust_deformed_bound (by norm_num) le_rfl K0 rt U).2
  have W:0≤A*u*Vdef 3 K c u-c*u:=by
    have W0:=mul_le_mul_of_nonneg_left Vb A0
    rw [Aq] at W0
    have z:=mul_le_mul_of_nonneg_right ((le_max_right 0 c).trans W0) U.1
    nlinarith
  have E:RNRealOp K c r (EuclideanBarrier K c) (fun _=>A) (fun _=>0) u=
      -V 3 K c u-A*u*Vdef 3 K c u-2*r*A:=by
    unfold RNRealOp EuclideanBarrier V Vdef fp c0 A
    ring
  rw [E]
  unfold V
  nlinarith only [W,mul_nonneg r0 A0,K0.le,sq_nonneg u]

lemma euclidean_barrier_tip {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c) (r0:0≤r):
    0≤2*r*EuclideanBarrierA K c+V 3 K c 1*EuclideanBarrier K c 1:=by
  have W:=euclidean_barrier_op K0 rt r0 (show (1:ℝ)∈Icc 0 1 by norm_num)
  unfold RNRealOp at W
  simp [f,fp] at W
  linarith

structure RealExteriorWave (K c r:ℝ) (Y D Z:ℝ→ℝ):Prop where
  fieldC:ContinuousOn Y (Icc 0 1)
  fieldD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u
  slopeD:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u
  eqn:∀u∈Ioo (0:ℝ) 1,RNRealOp K c r Y D Z u=0

def RealExteriorWave.endpoint {K c r:ℝ} {Y D Z:ℝ→ℝ} (_:RealExteriorWave K c r Y D Z):Prop:=
  Y 1=0∨(HasDerivWithinAt Y (D 1) (Iic 1) 1∧2*r*D 1+V 3 K c 1*Y 1=0)

theorem real_euclidean_nonnegative {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c) (r0:0≤r)
    {Y D Z:ℝ→ℝ} (J:RealExteriorWave K c r Y D Z) (E:J.endpoint) (src:0≤Y 0):
    ∀u∈Icc (0:ℝ) 1,0≤Y u:=by
  have IR:(-Y 1≤0)∨(HasDerivWithinAt (fun u=>-Y u) (-D 1) (Iic 1) 1∧
      2*r*(-D 1)+V 3 K c 1*(-Y 1)≤0):=by
    rcases E with H|⟨D,T⟩
    · exact Or.inl (by rw [H,neg_zero])
    · exact Or.inr ⟨D.neg,by linarith⟩
  have W:=extremal_shifted_comparison K0 rt r0 J.fieldC.neg
    (fun u U=>(J.fieldD u U).neg) (fun u U=>(J.slopeD u U).neg) (neg_nonpos.mpr src) IR
    (fun u U=>by
      have H:RNRealOp K c r (fun v=>-Y v) (fun v=>-D v) (fun v=>-Z v) u=
        -RNRealOp K c r Y D Z u:=by unfold RNRealOp;ring
      change 0≤RNRealOp K c r (fun v=>-Y v) (fun v=>-D v) (fun v=>-Z v) u
      rw [H,J.eqn u U,neg_zero])
  intro u U
  exact neg_nonpos.mp (W u U)

theorem real_euclidean_bounded {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c) (r0:0≤r)
    {Y D Z:ℝ→ℝ} (J:RealExteriorWave K c r Y D Z) (E:J.endpoint) (src:Y 0=1):
    ∀u∈Icc (0:ℝ) 1,Y u≤1+EuclideanBarrierA K c:=by
  let A:=EuclideanBarrierA K c
  have A0:0≤A:=euclidean_barrierA_nonneg K0 rt
  let H:=fun u=>Y u-EuclideanBarrier K c u
  let Hd:=fun u=>D u-A
  let Hz:=Z
  have B:∀u:ℝ,HasDerivAt (EuclideanBarrier K c) A u:=by
    intro u
    have d:=(((hasDerivAt_id' u).const_mul A).add_const 1)
    rw [mul_one] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [] with v
    unfold EuclideanBarrier A
    ring
  have C:ContinuousOn H (Icc 0 1):=J.fieldC.sub (fun u _=>(B u).continuousAt.continuousWithinAt)
  have P:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (Hd u) u:=fun u U=>(J.fieldD u U).fun_sub (B u)
  have Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt Hd (Hz u) u:=fun u U=>(J.slopeD u U).sub_const A
  have UV:H 0≤0:=by simp [H,EuclideanBarrier,src]
  have IR:H 1≤0∨(HasDerivWithinAt H (Hd 1) (Iic 1) 1∧2*r*Hd 1+V 3 K c 1*H 1≤0):=by
    rcases E with D|⟨T,F⟩
    · left
      unfold H EuclideanBarrier
      rw [D]
      nlinarith
    · right
      refine ⟨T.fun_sub (B 1).hasDerivWithinAt,?_⟩
      dsimp [Hd,H]
      have W:=euclidean_barrier_tip K0 rt r0
      dsimp [A]
      linarith
  have P0:∀u∈Ioo (0:ℝ) 1,0≤RNRealOp K c r H Hd Hz u:=by
    intro u U
    have E:=J.eqn u U
    have W:=euclidean_barrier_op K0 rt r0 (show u∈Icc (0:ℝ) 1 from ⟨U.1.le,U.2.le⟩)
    unfold RNRealOp at E W ⊢
    dsimp [H,Hd,Hz,A]
    linarith
  have L:=extremal_shifted_comparison K0 rt r0 C P Q UV IR P0
  intro u U
  have L0:=L u U
  dsimp [H,EuclideanBarrier] at L0
  have H0:=mul_le_mul_of_nonneg_left U.2 A0
  linarith

def staticSlopeFlux (Y D:ℝ→ℝ) (u:ℝ):ℝ:=f 3 u*(u*D u-Y u)
lemma static_slopeFlux_deriv {K c:ℝ} {Y D Z:ℝ→ℝ}
    (J:RealExteriorWave K c 0 Y D Z) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticSlopeFlux Y D) (u*Vdef 3 K c u*Y u) u:=by
  have E:=J.eqn u U
  have H:=((fp_is_deriv 3 u).fun_mul (((hasDerivAt_id' u).fun_mul (J.slopeD u U)).fun_sub (J.fieldD u U)))
  apply H.congr_deriv
  unfold RNRealOp V at E
  unfold Vdef c0 fp
  unfold fp at E
  linear_combination (norm:=ring) u*E

theorem static_slope_upper {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D Z:ℝ→ℝ} (J:RealExteriorWave K c 0 Y D Z)
    (pos:∀u∈Icc (0:ℝ) 1,0≤Y u)
    (tip:Tendsto (staticSlopeFlux Y D) (𝓝[<](1:ℝ)) (𝓝 0))
    {u:ℝ} (U:u∈Ioo 0 1):D u≤Y u/u:=by
  have M:MonotoneOn (staticSlopeFlux Y D) (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro v V;exact (static_slopeFlux_deriv J V).continuousAt.continuousWithinAt
    · intro v V;exact (static_slopeFlux_deriv J (interior_subset V)).differentiableAt.differentiableWithinAt
    · intro v V
      have W:v∈Ioo (0:ℝ) 1:=interior_subset V
      rw [(static_slopeFlux_deriv J W).deriv]
      have H:=robust_deformed_bound (by norm_num) le_rfl K0 rt (show v∈Icc (0:ℝ) 1 from ⟨W.1.le,W.2.le⟩)
      exact mul_nonneg (mul_nonneg W.1.le (H.1.le.trans H.2)) (pos v ⟨W.1.le,W.2.le⟩)
  have F:staticSlopeFlux Y D u≤0:=by
    apply ge_of_tendsto tip
    filter_upwards [Ioo_mem_nhdsLT U.2] with v V
    exact M U ⟨U.1.trans V.1,V.2⟩ V.1.le
  unfold staticSlopeFlux at F
  have f0:=ExtremeOuter.extreme_f_pos ⟨U.1.le,U.2⟩
  have h:u*D u-Y u≤0:=nonpos_of_mul_nonpos_right F f0
  apply (le_div_iff₀ U.1).mpr
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
