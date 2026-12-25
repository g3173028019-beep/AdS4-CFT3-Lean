import AdS4CFT3.ThermalHairBaldBFZeroAngleNamedCoefficientOrder
import AdS4CFT3.ThermalHairBaldBFSeriesBoundaryMaster
import AdS4CFT3.ThermalHairBaldBFSeriesHorizonMaster

/-! # Actual regular static scalar series includes the constant harmonic

The old exact static physical master series was packaged
for λ>0. For λ=0 the coefficient parameters are still
c=1 and q=3/16, so the same named convergent series has its
actual undivided static areal Weyl equations, regular tip
and strong BF trace. This zero-angle endpoint is needed to
identify the named coefficient threshold with the original
homogeneous reference, rather than infer it by formal
continuation of a positive-angular theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

theorem nonnegative_static_fieldShape_jet {lam x:ℝ} (lp:0≤lam) (xp:0<x) (x1:x<1):
    HasDerivAt (fieldShape lam 0) (first lam 0 x) x:=by
  have p:=physical_nonnegative_angular_params lp (z:=0) le_rfl
  have J:=wave_first_jet p.1 p.2 (x:=x) (by simpa [abs_of_pos xp] using x1)
  have e:fieldShape lam 0=raw lam 0:=by funext y;simp [fieldShape,amplitude]
  rw [e]
  exact J

theorem nonnegative_static_momentumShape_jet {lam x:ℝ} (lp:0≤lam) (xp:0<x) (x1:x<1):
    HasDerivAt (momentumShape lam 0) (((lam+3/4)/2)*fieldShape lam 0 x) x:=by
  have p:=physical_nonnegative_angular_params lp (z:=0) le_rfl
  have K:=wave_second_jet p.1 p.2 (x:=x) (by simpa [abs_of_pos xp] using x1)
  have E:=gauss_series_equation p.1 p.2 xp x1
  have I:=hasDerivAt_id' x
  have D:=(((hasDerivAt_const x (1:ℝ)).fun_sub I).fun_mul (I.fun_mul K)).const_mul 2
  have Q:HasDerivAt (momentumShape lam 0) _ x:=D.congr_of_eventuallyEq (Eventually.of_forall (fun y=>by
    unfold momentumShape amplitude first
    simp
    ring))
  apply Q.congr_deriv
  simp only [fieldShape,amplitude,Real.rpow_zero,one_mul,zero_div,raw,cpar,productPar] at E ⊢
  linear_combination 2*E

theorem actual_nonnegative_static_angular_scalar_mode {lam:ℝ} (lp:0≤lam):
    RealWeyl.Mode 1 lam 0 (field lam 0) (momentum lam 0):=by
  constructor
  · intro r h
    have p:0<r:=zero_lt_one.trans h
    have x:=coordinate_range h
    have f:RealWeyl.f 1 r=r^2*coordinate r:=by dsimp [RealWeyl.f,coordinate];field_simp [p.ne'] <;> ring
    apply ((nonnegative_static_fieldShape_jet lp x.1 x.2).comp r (coordinate_derivative p)).congr_deriv
    dsimp [field,momentum,momentumShape,amplitude,RealWeyl.kinetic]
    rw [f]
    simp only [zero_div,Real.rpow_zero,zero_mul,one_mul,add_zero]
    field_simp [p.ne',x.1.ne']
    dsimp [coordinate]
    field_simp [p.ne'] <;> ring
  · intro r h
    have p:0<r:=zero_lt_one.trans h
    have x:=coordinate_range h
    apply ((nonnegative_static_momentumShape_jet lp x.1 x.2).comp r (coordinate_derivative p)).congr_deriv
    unfold field RealWeyl.potential RealWeyl.angular
    ring

theorem actual_nonnegative_static_angular_horizon {lam:ℝ} (lp:0≤lam):
    Tendsto (field lam 0) (𝓝[>](1:ℝ)) (𝓝 1)∧Tendsto (momentum lam 0) (𝓝[>](1:ℝ)) (𝓝 0):=by
  have p:=physical_nonnegative_angular_params lp (z:=0) le_rfl
  have W:=wave_first_jet p.1 p.2 (x:=0) (by norm_num)
  have V:=wave_second_jet p.1 p.2 (x:=0) (by norm_num)
  have E:wave (cpar 0) (productPar lam 0) 0=1:=wave_tip _ _
  have F:Tendsto (raw lam 0) (𝓝[>](0:ℝ)) (𝓝 1):=by
    change Tendsto (wave (cpar 0) (productPar lam 0)) _ _
    rw [←E]
    exact W.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:Tendsto (first lam 0) (𝓝[>](0:ℝ)) (𝓝 (first lam 0 0)):=
    V.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have X:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · change Tendsto (fun r=>fieldShape lam 0 (coordinate r)) (𝓝[>] (1:ℝ)) (𝓝 1)
    simpa [fieldShape,amplitude,Function.comp_def] using F.comp coordinate_to_horizon
  · have j:=((tendsto_const_nhds (x:=1)).sub X).mul ((X.mul D).const_mul 2)
    change Tendsto (fun r=>momentumShape lam 0 (coordinate r)) (𝓝[>] (1:ℝ)) (𝓝 0)
    simpa [Function.comp_def,mul_assoc,momentumShape,amplitude] using j.comp coordinate_to_horizon

theorem nonnegative_static_prefactored_normal {lam:ℝ} (lp:0≤lam):
    Tendsto (fun x=>Real.log (1-x)*(momentumShape lam 0 x-α lam 0)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  let c:=cpar 0
  let q:=productPar lam 0
  let K:=logCoefficient c q
  have p:=physical_nonnegative_angular_params lp (z:=0) le_rfl
  have N:=actual_strong_normal p.1 p.2
  have X:Tendsto (fun x:ℝ=>x) (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:=((X.mul N).const_mul 2).sub (log_tail.const_mul (2*K))
  apply (show Tendsto (fun x:ℝ=>2*(x*(Real.log (1-x)*normalError c q x))-
    2*K*((1-x)*Real.log (1-x))) (𝓝[<](1:ℝ)) (𝓝 0) by simpa using C).congr'
  filter_upwards with x
  unfold normalError momentumShape α amplitude first
  simp only [zero_div,Real.rpow_zero,mul_one,one_mul,zero_mul,add_zero]
  ring

theorem actual_nonnegative_static_angular_BF_trace {lam μ:ℝ} (lp:0≤lam) (mp:0<μ):
    RealWeyl.StrongBF (fun r=>Real.log (r/μ)) (field lam 0) (momentum lam 0) (α lam 0) (β lam 0 μ):=by
  have p:=physical_nonnegative_angular_params lp (z:=0) le_rfl
  constructor
  · have A:=(actual_zero_balanced_finite_part p.1 p.2).comp coordinate_to_boundary
    apply (show Tendsto (fun r=>fieldShape lam 0 (coordinate r)+
      logCoefficient (cpar 0) (productPar lam 0)*Real.log (1-coordinate r)+α lam 0*Real.log μ)
      atTop (𝓝 (β lam 0 μ)) by simpa [β,fieldShape,amplitude,raw,Function.comp_def] using A.add_const (α lam 0*Real.log μ)).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [boundary_log_identity hr mp]
    unfold field α
    ring
  · have L:Tendsto (fun x=>Real.log (1-x)) (𝓝[<](1:ℝ)) atBot:=Real.tendsto_log_nhdsGT_zero.comp sub_to_positive_zero
    have N:=nonnegative_static_prefactored_normal lp
    have J:=N.mul (tendsto_inv_atBot_zero.comp L)
    have a:Tendsto (fun x=>momentumShape lam 0 x-α lam 0) (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply (show Tendsto (fun x=>Real.log (1-x)*(momentumShape lam 0 x-α lam 0)*(Real.log (1-x))⁻¹)
        (𝓝[<](1:ℝ)) (𝓝 0) by simpa using J).congr'
      filter_upwards [L.eventually_ne_atBot 0] with x n
      field_simp [n]
    have C:=((N.const_mul (-(1/2:ℝ))).sub (a.const_mul (Real.log μ))).comp coordinate_to_boundary
    apply (show Tendsto (fun r=>-(1/2:ℝ)*(Real.log (1-coordinate r)*(momentumShape lam 0 (coordinate r)-α lam 0))-
        Real.log μ*(momentumShape lam 0 (coordinate r)-α lam 0)) atTop (𝓝 0) by simpa [Function.comp_def] using C).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [boundary_log_identity hr mp]
    unfold momentum
    ring

#print axioms actual_nonnegative_static_angular_scalar_mode
#print axioms actual_nonnegative_static_angular_BF_trace
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
