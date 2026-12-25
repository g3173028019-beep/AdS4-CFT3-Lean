import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalEuclideanLimit
/-!
# Uniform Euclidean matching for a positive extremal load

The actual maximum principle extends to any potential strictly
positive on the exterior and at the double horizon. If the
static selected branch has continuous ordinary slope and
vanishing field and slope at the horizon, a uniform positive
lower bound on the potential gives quantitative O(r) global
field and actual UV slope matching. This separates the
positive-minus branch from the small-power or sign-changing
plus branch, rather than assuming both have the same limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def positiveEuclideanOp (V:ℝ→ℝ) (r:ℝ) (Y D Z:ℝ→ℝ) (u:ℝ):ℝ:=
  f 3 u*Z u+(fp 3 u-2*r)*D u-V u*Y u

theorem extremal_positive_comparison {r:ℝ} (r0:0<r)
    {V:ℝ→ℝ} (Vp:∀u∈Ioo (0:ℝ) 1,0<V u) (V1:0<V 1)
    {Y D Z:ℝ→ℝ} (C:ContinuousOn Y (Icc 0 1))
    (P:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u)
    (Q:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)
    (T:HasDerivWithinAt Y (D 1) (Iic 1) 1)
    (UV:Y 0≤0) (IR:2*r*D 1+V 1*Y 1≤0)
    (E:∀u∈Ioo (0:ℝ) 1,0≤positiveEuclideanOp V r Y D Z u):
    ∀u∈Icc (0:ℝ) 1,Y u≤0:=by
  obtain ⟨m,M,H⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) C
  have h:Y m≤0:=by
    by_contra n
    have pos:0<Y m:=lt_of_not_ge n
    rcases M.1.eq_or_lt with h|h
    · subst m;exact (not_le_of_gt pos) UV
    rcases M.2.eq_or_lt with h'|h'
    · subst m
      have d:=actual_left_deriv_at_max_nonneg H T
      have h1:=mul_nonneg (show 0≤2*r by positivity) d
      have h2:=mul_pos V1 pos
      linarith
    · have U:m∈Ioo (0:ℝ) 1:=⟨h,h'⟩
      have d0:D m=0:=(H.isLocalMax (Icc_mem_nhds U.1 U.2)).hasDerivAt_eq_zero (P m U)
      have z:=actual_second_nonpos_at_max U H C P (Q m U)
      have e:=E m U
      unfold positiveEuclideanOp at e
      rw [d0,mul_zero,add_zero] at e
      have fz:=mul_nonpos_of_nonneg_of_nonpos (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).le z
      have pz:=mul_pos (Vp m U) pos
      linarith
  intro u U
  exact (H U).trans h

lemma positive_barrier_coercive {q u:ℝ} {V:ℝ→ℝ} (q0:0<q)
    (U:u∈Icc 0 1) (H:q≤V u):
    min 1 q/4≤f 3 u+V u*opticalBarrier u:=by
  have hb:0≤opticalBarrier u:=by
    unfold opticalBarrier
    nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]
  have F:f 3 u=(1-u)^2*(1+2*u+3*u^2):=by unfold f;ring
  have f0:0≤f 3 u:=by rw [F];positivity [U.1]
  by_cases L:u≤1/2
  · have A:(1:ℝ)/4≤(1-u)^2:=by
      nlinarith [mul_nonneg (show 0≤1-u-1/2 by linarith) (show 0≤1-u+1/2 by linarith)]
    have B:(1-u)^2≤f 3 u:=by
      rw [F];exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg u,U.1])
    have C:=mul_nonneg (q0.le.trans H) hb
    linarith [min_le_left (1:ℝ) q]
  · have u2:1/2≤u:=le_of_not_ge L
    have B:(1:ℝ)/4≤opticalBarrier u:=by
      unfold opticalBarrier;nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]
    have C:=mul_le_mul H B (by norm_num:0≤(1:ℝ)/4) (q0.le.trans H)
    linarith [min_le_right (1:ℝ) q]

lemma positive_barrier_op_bound {r q u:ℝ} {V:ℝ→ℝ} (r0:0≤r) (q0:0<q) (U:u∈Icc 0 1)
    (H:q≤V u):
    positiveEuclideanOp V r opticalBarrier opticalBarrierD opticalBarrierDD u≤ -(min 1 q/4):=by
  have W:=positive_barrier_coercive q0 U H
  have A:=mul_nonneg (show 0≤2*r-fp 3 u by linarith [optical_fp_nonpos U]) (sub_nonneg.mpr U.2)
  unfold positiveEuclideanOp opticalBarrierD opticalBarrierDD
  nlinarith only [W,A]

structure RealExtremalRadialJet (Y D Z:ℝ→ℝ):Prop where
  fieldC:ContinuousOn Y (Icc 0 1)
  slopeC:ContinuousOn D (Icc 0 1)
  fieldD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u
  slopeD:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u
  uvD:HasDerivWithinAt Y (D 0) (Ici 0) 0
  tipD:HasDerivWithinAt Y (D 1) (Iic 1) 1

/-- A genuine positive-load static and Euclidean wave with
identical normalized UV source, and true endpoint slopes,
are quantitatively matched. No existence or compactness
assumption about a complex-frequency curve is hidden here;
the static bounded slope is the only comparison constant. -/
theorem positive_euclidean_matching {r q M:ℝ} (r0:0<r) (q0:0<q) (M0:0≤M)
    {V:ℝ→ℝ} (Vq:∀u∈Icc (0:ℝ) 1,q≤V u)
    {Y D Z X E W:ℝ→ℝ}
    (J:RealExtremalRadialJet Y D Z) (K:RealExtremalRadialJet X E W)
    (eqY:∀u∈Ioo (0:ℝ) 1,positiveEuclideanOp V r Y D Z u=0)
    (eqX:∀u∈Ioo (0:ℝ) 1,positiveEuclideanOp V 0 X E W u=0)
    (src:Y 0=X 0) (tipY:2*r*D 1+V 1*Y 1=0)
    (tipX:X 1=0) (tipE:E 1=0)
    (Mb:∀u∈Icc (0:ℝ) 1,|E u|≤M):
    let β:=8*M/min 1 q
    (∀u∈Icc (0:ℝ) 1,X u-β*r*opticalBarrier u≤Y u∧Y u≤X u+β*r*opticalBarrier u)∧
    E 0-β*r≤D 0∧D 0≤E 0+β*r:=by
  let β:=8*M/min 1 q
  have n:0<min (1:ℝ) q:=lt_min (by norm_num) q0
  have b0:0≤β:=by dsimp [β];positivity
  have bEq:β*(min 1 q/4)=2*M:=by dsimp [β];field_simp [n.ne'];ring
  have P:∀u∈Ioo (0:ℝ) 1,0<V u:=fun u U=>q0.trans_le (Vq u ⟨U.1.le,U.2.le⟩)
  have V1:0<V 1:=q0.trans_le (Vq 1 (by norm_num))
  have HC:ContinuousOn opticalBarrier (Icc 0 1):=fun u _=>(optical_barrier_deriv u).continuousAt.continuousWithinAt
  let L:=fun u=>X u-Y u-β*r*opticalBarrier u
  let Ld:=fun u=>E u-D u-β*r*opticalBarrierD u
  let Lz:=fun u=>W u-Z u-β*r*opticalBarrierDD u
  have LC:ContinuousOn L (Icc 0 1):=(K.fieldC.sub J.fieldC).sub (HC.const_mul _)
  have LD:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (Ld u) u:=fun u U=>
    ((K.fieldD u U).fun_sub (J.fieldD u U)).fun_sub ((optical_barrier_deriv u).const_mul _)
  have LZ:∀u∈Ioo (0:ℝ) 1,HasDerivAt Ld (Lz u) u:=fun u U=>
    ((K.slopeD u U).fun_sub (J.slopeD u U)).fun_sub ((optical_barrier_second u).const_mul _)
  have LT:HasDerivWithinAt L (Ld 1) (Iic 1) 1:=
    (K.tipD.fun_sub J.tipD).fun_sub ((optical_barrier_deriv 1).const_mul _).hasDerivWithinAt
  have L0:L 0=0:=by dsimp [L,opticalBarrier];rw [src];ring
  have LI:2*r*Ld 1+V 1*L 1≤0:=by
    dsimp [Ld,L,opticalBarrierD,opticalBarrier]
    rw [tipX,tipE]
    have h:=mul_nonneg (mul_nonneg b0 r0.le) V1.le
    nlinarith [tipY,h]
  have LE:∀u∈Ioo (0:ℝ) 1,0≤positiveEuclideanOp V r L Ld Lz u:=by
    intro u U
    have U':u∈Icc (0:ℝ) 1:=⟨U.1.le,U.2.le⟩
    have H:=mul_le_mul_of_nonneg_left (positive_barrier_op_bound r0.le q0 U' (Vq u U')) (mul_nonneg b0 r0.le)
    have Mb' := (abs_le.mp (Mb u U')).2
    have M':=mul_le_mul_of_nonneg_left Mb' (show 0≤2*r by positivity)
    have RY:=eqY u U
    have RX:=eqX u U
    have J0:positiveEuclideanOp V r L Ld Lz u=
        positiveEuclideanOp V 0 X E W u-2*r*E u-positiveEuclideanOp V r Y D Z u-
          β*r*positiveEuclideanOp V r opticalBarrier opticalBarrierD opticalBarrierDD u:=by
      unfold positiveEuclideanOp L Ld Lz;ring
    rw [J0,RY,RX]
    have b:β*r*(-(min 1 q/4))= -2*M*r:=by rw [show β*r*(-(min 1 q/4))= -(β*(min 1 q/4))*r by ring,bEq];ring
    rw [b] at H
    linarith
  have lower:=extremal_positive_comparison r0 P V1 LC LD LZ LT L0.le LI LE
  let F:=fun u=>Y u-X u-β*r*opticalBarrier u
  let Fd:=fun u=>D u-E u-β*r*opticalBarrierD u
  let Fz:=fun u=>Z u-W u-β*r*opticalBarrierDD u
  have FC:ContinuousOn F (Icc 0 1):=(J.fieldC.sub K.fieldC).sub (HC.const_mul _)
  have FD:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (Fd u) u:=fun u U=>
    ((J.fieldD u U).fun_sub (K.fieldD u U)).fun_sub ((optical_barrier_deriv u).const_mul _)
  have FZ:∀u∈Ioo (0:ℝ) 1,HasDerivAt Fd (Fz u) u:=fun u U=>
    ((J.slopeD u U).fun_sub (K.slopeD u U)).fun_sub ((optical_barrier_second u).const_mul _)
  have FT:HasDerivWithinAt F (Fd 1) (Iic 1) 1:=
    (J.tipD.fun_sub K.tipD).fun_sub ((optical_barrier_deriv 1).const_mul _).hasDerivWithinAt
  have F0:F 0=0:=by dsimp [F,opticalBarrier];rw [src];ring
  have FI:2*r*Fd 1+V 1*F 1≤0:=by
    dsimp [Fd,F,opticalBarrierD,opticalBarrier]
    rw [tipX,tipE]
    have h:=mul_nonneg (mul_nonneg b0 r0.le) V1.le
    nlinarith [tipY,h]
  have FE:∀u∈Ioo (0:ℝ) 1,0≤positiveEuclideanOp V r F Fd Fz u:=by
    intro u U
    have U':u∈Icc (0:ℝ) 1:=⟨U.1.le,U.2.le⟩
    have H:=mul_le_mul_of_nonneg_left (positive_barrier_op_bound r0.le q0 U' (Vq u U')) (mul_nonneg b0 r0.le)
    have Mb' := (abs_le.mp (Mb u U')).1
    have M':=mul_le_mul_of_nonneg_left Mb' (show 0≤2*r by positivity)
    have RY:=eqY u U
    have RX:=eqX u U
    have J0:positiveEuclideanOp V r F Fd Fz u=
        positiveEuclideanOp V r Y D Z u-positiveEuclideanOp V 0 X E W u+2*r*E u-
          β*r*positiveEuclideanOp V r opticalBarrier opticalBarrierD opticalBarrierDD u:=by
      unfold positiveEuclideanOp F Fd Fz;ring
    rw [J0,RY,RX]
    have b:β*r*(-(min 1 q/4))= -2*M*r:=by rw [show β*r*(-(min 1 q/4))= -(β*(min 1 q/4))*r by ring,bEq];ring
    rw [b] at H
    linarith
  have upper:=extremal_positive_comparison r0 P V1 FC FD FZ FT F0.le FI FE
  refine ⟨?_,?_,?_⟩
  · intro u U
    have l:=lower u U
    have h:=upper u U
    dsimp [L,F] at l h
    constructor <;>linarith
  · have H:=actual_right_deriv_nonpos_at_zero L0 lower
      ((K.uvD.fun_sub J.uvD).fun_sub ((optical_barrier_deriv 0).const_mul (β*r)).hasDerivWithinAt)
    dsimp [opticalBarrierD] at H
    linarith
  · have H:=actual_right_deriv_nonpos_at_zero F0 upper
      ((J.uvD.fun_sub K.uvD).fun_sub ((optical_barrier_deriv 0).const_mul (β*r)).hasDerivWithinAt)
    dsimp [opticalBarrierD] at H
    linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
