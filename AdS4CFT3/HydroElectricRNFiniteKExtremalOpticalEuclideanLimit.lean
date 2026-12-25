import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalBarrier
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# Actual quantitative homogeneous optical Euclidean limit

For every strict real positive Laplace frequency r, the
genuine unit-source extremal optical field is enclosed by
  1−u ≤ Re L_r(u) ≤ 1−u+8r(u−u²/2).
The comparison uses its true two radial derivatives and
actual finite horizon slope. Taking the actual UV one-sided
derivative of the two inequalities yields the rigorous
normal-slope estimate
  −1 ≤ Re L_r'(0) ≤ −1+8r.
This is a matching result along the positive Euclidean
frequency ray, not a statement about arbitrary complex
frequency or the oscillatory real-time limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma actual_right_deriv_nonpos_at_zero {F:ℝ→ℝ} {d:ℝ}
    (F0:F 0=0) (C:∀u∈Icc (0:ℝ) 1,F u≤0)
    (D:HasDerivWithinAt F d (Ici 0) 0):d≤0:=by
  have T:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp
    (D.mono Ioi_subset_Ici_self)
  apply le_of_tendsto T
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  rw [slope_def_field,F0,sub_zero,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (C u ⟨U.1.le,U.2.le⟩) U.1.le

theorem true_extremal_optical_euclidean_bracket {r:ℝ} (r0:0<r) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 0 (r:ℂ) Y D) (src:Y 0=1)
    (IR:2*r*(D 1).re+12*(Y 1).re=0):
    (∀u∈Icc (0:ℝ) 1,opticalStaticReal u≤(Y u).re ∧ (Y u).re≤opticalUpper r u)∧
    -1≤(D 0).re ∧ (D 0).re≤ -1+8*r:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  have C:=axial_extremal_third_regular S s0 A
  let y:=fun u=>(Y u).re
  let d:=fun u=>(D u).re
  let z:=fun u=>(axialOriginalSecond 0 0 (r:ℂ) Y D u).re
  have YD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u:=by
    intro u U;obtain ⟨_,P,_,_⟩:=A.equation u U;exact P
  have yc:ContinuousOn y (Icc 0 1):=Complex.continuous_re.comp_continuousOn A.fieldC
  have yd:∀u∈Ioo (0:ℝ) 1,HasDerivAt y (d u) u:=fun u U=>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (YD u U)
  have zd:∀u∈Ioo (0:ℝ) 1,HasDerivAt d (z u) u:=fun u U=>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (C.secondD u U)
  have tip:HasDerivWithinAt y (d 1) (Iic 1) 1:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 1
      (Polar.ComponentCompat.horizon_derivative (A.fieldC.mono Ioc_subset_Icc_self)
        (A.slopeC.mono Ioc_subset_Icc_self) YD)
  have uv:HasDerivWithinAt y (d 0) (Ici 0) 0:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
      (Polar.ComponentCompat.boundary_derivative (A.fieldC.mono Ico_subset_Icc_self)
        (A.slopeC.mono Ico_subset_Icc_self) YD)
  have E:∀u∈Ioo (0:ℝ) 1,euclideanOpticalOp r y d z u=0:=by
    intro u U
    obtain ⟨Z,P,Q,H⟩:=A.equation u U
    have Z0:=Q.unique (C.secondD u U)
    rw [Z0] at H
    unfold V at H
    have K:=congrArg Complex.re H
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.zero_re,Complex.zero_im] at K
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at K
    unfold euclideanOpticalOp y d z
    linear_combination (norm:=ring) K
  have y0:y 0=1:=by dsimp [y];rw [src];norm_num
  let L:=fun u=>opticalStaticReal u-y u
  let Ld:=fun u=>opticalStaticRealD u-d u
  let Lz:=fun u=>opticalStaticRealDD u-z u
  have C0:ContinuousOn opticalStaticReal (Icc 0 1):=fun u _=>(optical_static_real_deriv u).continuousAt.continuousWithinAt
  have LC:ContinuousOn L (Icc 0 1):=C0.sub yc
  have LD:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (Ld u) u:=fun u U=>
    (optical_static_real_deriv u).fun_sub (yd u U)
  have LZ:∀u∈Ioo (0:ℝ) 1,HasDerivAt Ld (Lz u) u:=fun u U=>
    (optical_static_real_second u).fun_sub (zd u U)
  have LT:HasDerivWithinAt L (Ld 1) (Iic 1) 1:=
    (optical_static_real_deriv 1).hasDerivWithinAt.fun_sub tip
  have L0:L 0=0:=by dsimp [L,opticalStaticReal];rw [y0];ring
  have LI:2*r*Ld 1+12*L 1≤0:=by
    have H:=optical_static_horizon_inequality r
    dsimp [Ld,L,d,y]
    linarith
  have LE:∀u∈Ioo (0:ℝ) 1,0≤euclideanOpticalOp r L Ld Lz u:=by
    intro u U
    have H:=optical_static_op r u
    have A:=E u U
    unfold euclideanOpticalOp at *
    dsimp [L,Ld,Lz]
    linarith
  have low:=extremal_optical_comparison r0 LC LD LZ LT L0.le LI LE
  let W:=fun u=>y u-opticalUpper r u
  let Wd:=fun u=>d u-opticalUpperD r u
  let Wz:=fun u=>z u-opticalUpperDD r u
  have WC:ContinuousOn W (Icc 0 1):=yc.sub
    (fun u _=>(optical_upper_deriv r u).continuousAt.continuousWithinAt)
  have WD:∀u∈Ioo (0:ℝ) 1,HasDerivAt W (Wd u) u:=fun u U=>
    (yd u U).fun_sub (optical_upper_deriv r u)
  have WZ:∀u∈Ioo (0:ℝ) 1,HasDerivAt Wd (Wz u) u:=fun u U=>
    (zd u U).fun_sub (optical_upper_second r u)
  have WT:HasDerivWithinAt W (Wd 1) (Iic 1) 1:=
    tip.fun_sub (optical_upper_deriv r 1).hasDerivWithinAt
  have W0:W 0=0:=by dsimp [W,opticalUpper,opticalStaticReal,opticalBarrier];rw [y0];ring
  have WI:2*r*Wd 1+12*W 1≤0:=by
    have H:=optical_upper_horizon_inequality r
    dsimp [Wd,W,d,y]
    linarith
  have WE:∀u∈Ioo (0:ℝ) 1,0≤euclideanOpticalOp r W Wd Wz u:=by
    intro u U
    have H:=optical_upper_op_nonpos r0.le ⟨U.1.le,U.2.le⟩
    have A:=E u U
    unfold euclideanOpticalOp at *
    dsimp [W,Wd,Wz]
    linarith
  have high:=extremal_optical_comparison r0 WC WD WZ WT W0.le WI WE
  refine ⟨fun u U=>⟨sub_nonpos.mp (low u U),sub_nonpos.mp (high u U)⟩,?_,?_⟩
  · have P:=actual_right_deriv_nonpos_at_zero L0 low
      ((optical_static_real_deriv 0).hasDerivWithinAt.fun_sub uv)
    dsimp [opticalStaticRealD,d] at P
    linarith
  · have P:=actual_right_deriv_nonpos_at_zero W0 high
      (uv.fun_sub (optical_upper_deriv r 0).hasDerivWithinAt)
    dsimp [opticalUpperD,opticalStaticRealD,opticalBarrierD,d] at P
    linarith

theorem actual_extremal_optical_euclidean_limit {r:ℝ} (r0:0<r):
    ∃Y D:ℝ→ℂ,RegularEF 3 0 0 (r:ℂ) Y D∧Y 0=1∧
      (∀u∈Icc (0:ℝ) 1,opticalStaticReal u≤(Y u).re∧(Y u).re≤opticalUpper r u) ∧
      -1≤(D 0).re ∧ (D 0).re≤ -1+8*r∧
      (∀U E:ℝ→ℂ,RegularEF 3 0 0 (r:ℂ) U E→U 0=1→-1≤(E 0).re ∧ (E 0).re≤ -1+8*r):=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  have rt:rootEq 3 0 0:=by unfold rootEq;norm_num
  obtain ⟨H,Y,D,A,src,HY,HD⟩:=axial_extremal_strong_dirichlet (by norm_num:0≤(0:ℝ)) rt S s0 1
  have IR:2*r*(D 1).re+12*(Y 1).re=0:=by
    rw [HY,HD]
    norm_num [V]
    rw [show 2*(r:ℂ)=((2*r:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re]
    simp [Complex.mul_re]
    field_simp [r0.ne']
    ring
  obtain ⟨E,L,U⟩:=true_extremal_optical_euclidean_bracket r0 A src IR
  refine ⟨Y,D,A,src,E,L,U,?_⟩
  intro X DX B x0
  have eq:=axial_arbitrary_regular_unique (by norm_num:0≤(0:ℝ)) rt S s0 B A (x0.trans src.symm)
  have d0:=slope_eqOn B A eq (show (0:ℝ)∈Icc 0 1 by norm_num)
  rw [d0]
  exact ⟨L,U⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
