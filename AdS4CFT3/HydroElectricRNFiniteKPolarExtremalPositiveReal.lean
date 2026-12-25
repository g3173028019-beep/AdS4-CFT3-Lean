import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverse
/-!
# Actual extremal polar Robin positive-real admittance

At exact a=3 and K>0, the genuine physical shifted energy
is strictly positive in the open causal half-plane. The
true Wronskian supplies the independent imaginary-axis
strict positivity. Both establish Re(−sY(0))>0 at unit
Robin source, with no zero-frequency or hot-lapse limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma extremal_unit_Robin_horizon_ne {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y) (src:extRobin K c s Y=1):
    H≠0:=by
  intro e
  subst H
  have B:SingleSolves s (w 3 s) (loadP 3 K c) 0 (fun x=>0*Y x):=by
    simpa only [mul_zero] using A.scale 0
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have E:=single_unique P s0 A B
  have q:=ext_robin_local K c s E
  rw [ext_robin_scale,zero_mul,src] at q
  exact one_ne_zero q

theorem extremal_unit_polar_admittance_open {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (hs:0<s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y) (src:extRobin K c s Y=1):
    0<(-s*Y 1).re:=by
  let F:=Polar.flux 3 K c s (extSchY s Y) (extSchP K c s Y)
  have W:=ext_actual_wave K0 rt hs.le s0 A
  have mono:=ext_flux_monotone K0 rt W hs.le
  have D:=ext_boundary_shift K0 rt hs.le A
  rw [src] at D
  have UV:Tendsto F (𝓝[>](0:ℝ)) (𝓝 ((s*Y 1).re)):=by
    change Tendsto (fun u=>dot (s*extSchY s Y u)
      (shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u))) _ _
    simpa [dot] using dot_limit ((ext_boundary_field A).const_mul s) D
  have IR:=ext_growing_tip K0 rt hs A
  have m:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have lo:(s*Y 1).re≤F (1/2):=by
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT m.1] with u U
    exact mono ⟨U.1,U.2.trans m.2⟩ m U.2.le
  have hi:F (1/2)≤0:=by
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT m.2] with u U
    exact mono m ⟨m.1.trans U.1,U.2⟩ U.1.le
  have nonpos:=lo.trans hi
  have strict:(s*Y 1).re<0:=by
    by_contra n
    have e:(s*Y 1).re=0:=le_antisymm nonpos (le_of_not_gt n)
    rw [e] at UV
    have Z:=ext_no_growing K0 rt W hs UV IR
    have T:Tendsto (fun u=>Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
      have R:=Z u U
      unfold extSchY at R
      exact ((mul_eq_zero.mp R).resolve_left (Complex.exp_ne_zero _)).symm
    exact extremal_unit_Robin_horizon_ne K0 rt hs.le s0 A src (tendsto_nhds_unique (ext_ir_Y A) T)
  rw [neg_mul,Complex.neg_re]
  exact neg_pos.mpr strict

theorem extremal_unit_polar_admittance_axis {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (axis:s.re=0) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y) (src:extRobin K c s Y=1):
    0<(-s*Y 1).re:=by
  have S:0≤s.re:=le_of_eq axis.symm
  have H0:=extremal_unit_Robin_horizon_ne K0 rt S s0 A src
  have W:=ext_actual_wave K0 rt S s0 A
  have D:=ext_boundary_shift K0 rt S A
  rw [src] at D
  have UV:Tendsto (fun u=>cross (extSchY s Y u) (extSchP K c s Y u)) (𝓝[>](0:ℝ)) (𝓝 (-(Y 1).im)):=by
    have F:=cross_limit (ext_boundary_field A) D
    have T:Tendsto (fun u=>cross (extSchY s Y u) (shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u)))
      (𝓝[>](0:ℝ)) (𝓝 (-(Y 1).im)):=by simpa [cross] using F
    exact T.congr' (Eventually.of_forall (fun u=>Polar.cross_shift 3 K c u _ _))
  have IR:=ext_real_axis_tip K0 rt axis A
  let m:ℝ:=1/2
  have M:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  have E:∀u∈Ioo (0:ℝ) 1,cross (extSchY s Y u) (extSchP K c s Y u)=
      cross (extSchY s Y m) (extSchP K c s Y m):=fun u U=>Polar.cross_const axis W U M
  have L:Tendsto (fun _:ℝ=>cross (extSchY s Y m) (extSchP K c s Y m)) (𝓝[>](0:ℝ)) (𝓝 (-(Y 1).im)):=by
    apply UV.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact E u U
  have R:Tendsto (fun _:ℝ=>cross (extSchY s Y m) (extSchP K c s Y m)) (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq H)):=by
    apply IR.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact E u U
  have Q:= (tendsto_nhds_unique L tendsto_const_nhds).trans (tendsto_nhds_unique R tendsto_const_nhds).symm
  have si:s.im≠0:=by intro e;apply s0;apply Complex.ext <;>simp [axis,e]
  have h:0<normSq H:=lt_of_le_of_ne (normSq_nonneg _) (fun z=>H0 (normSq_eq_zero.mp z.symm))
  simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,axis,neg_zero,zero_mul,zero_sub,neg_mul,neg_neg]
  have E':(Y 1).im=s.im*normSq H:=by linarith
  rw [E']
  nlinarith only [mul_pos (sq_pos_of_ne_zero si) h]

theorem actual_extremal_polar_positive_real {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:Polar.Regular 3 K c s Y D) (src:robin K c s Y D=1):
    0<(-s*Y 0).re:=by
  have B:=arbitrary_regular_single K0 rt S s0 A
  have E:extRobin K c s (regularLight Y)=1:=(regular_robin_eq K0 rt S A).trans src
  have T:0<(-s*regularLight Y 1).re:=by
    rcases S.lt_or_eq with hs|axis
    · exact extremal_unit_polar_admittance_open K0 rt hs s0 B E
    · exact extremal_unit_polar_admittance_axis K0 rt axis.symm s0 B E
  unfold regularLight at T
  rw [compactExtend_eq _ (show (1:ℝ)∈Icc 0 1 by norm_num),sub_self] at T
  exact T

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
