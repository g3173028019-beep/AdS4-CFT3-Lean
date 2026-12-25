import AdS4CFT3.ThermalHairBaldBFPhysicalSeriesMaster
import AdS4CFT3.ThermalHairBaldBFZeroBalancedStrongNormal
import AdS4CFT3.ThermalHairSchwarzBFRealRobinThreshold

/-!
# Actual physical strong boundary traces of the scalar master

Transport the finite part and strong normal limits from x→1⁻ to
the actual areal radius r→∞. The optical factor x^(z/2) has value
one at the boundary and a finite derivative there. Its deviation
times log(1-x) vanishes, preserving the exact logarithmic BF
coefficient and finite Robin response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def α (lam z : ℝ):=2*logCoefficient (cpar z) (productPar lam z)
def β (lam z μ : ℝ):=finiteCoefficient (cpar z) (productPar lam z)+α lam z*log μ

theorem coordinate_to_boundary : Tendsto coordinate atTop (𝓝[<](1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold coordinate;simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.pow 2)
  · exact (eventually_gt_atTop 1).mono (fun r h=>(coordinate_range h).2)

theorem boundary_log_identity {r μ : ℝ} (hr : 1<r) (mp : 0<μ):
    log (r/μ)=-(1/2)*log (1-coordinate r)-log μ:=by
  have p:0<r:=by linarith
  rw [Real.log_div p.ne' mp.ne']
  have e:1-coordinate r=(r⁻¹)^2:=by dsimp [coordinate];ring
  rw [e,Real.log_pow,Real.log_inv];push_cast;ring

theorem log_tail : Tendsto (fun x : ℝ=>(1-x)*log (1-x)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have e:=(tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).comp sub_to_positive_zero
  simpa [Function.comp_def,Real.rpow_one,mul_comm] using e

theorem log_squared_tail_no_div:
    Tendsto (fun x : ℝ=>(1-x)*log (1-x)^2) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have a:=logarithmic_squared_tail.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun x : ℝ=>x) (𝓝[<]1) (𝓝 1))
  apply (show Tendsto (fun x : ℝ=>(1-x)*log (1-x)^2/x*x) (𝓝[<]1) (𝓝 0) by simpa using a).congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx;field_simp [hx.1.ne']

theorem amplitude_to_one (z : ℝ):Tendsto (amplitude z) (𝓝[<](1:ℝ)) (𝓝 1):=by
  have J:=amplitude_derivative (z:=z) (x:=1) zero_lt_one
  have e:amplitude z 1=1:=one_rpow _
  have j:Tendsto (amplitude z) (𝓝[<](1:ℝ)) (𝓝 (amplitude z 1)):=J.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [e] using j

theorem amplitude_log_error (z : ℝ):
    Tendsto (fun x=>(amplitude z x-1)*log (1-x)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have J:=amplitude_derivative (z:=z) (x:=1) zero_lt_one
  have h:𝓝[<](1:ℝ)≤𝓝[≠](1:ℝ):=nhdsWithin_mono _ (fun _ h=>ne_of_lt h)
  have q:=J.tendsto_slope.mono_left h
  have m:=q.mul log_tail.neg
  apply (show Tendsto (fun x=>slope (amplitude z) 1 x*(-((1-x)*log (1-x)))) (𝓝[<](1:ℝ)) (𝓝 0) by simpa using m).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)) (a:=1)] with x hx
  rw [slope_def_field,show amplitude z 1=1 from one_rpow _]
  field_simp [sub_ne_zero.mpr (show x<1 from hx).ne] <;> ring

theorem prefactored_finite {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Tendsto (fun x=>fieldShape lam z x+logCoefficient (cpar z) (productPar lam z)*log (1-x))
      (𝓝[<](1:ℝ)) (𝓝 (finiteCoefficient (cpar z) (productPar lam z))) :=by
  have p:=physical_params lp zp
  have u:=actual_zero_balanced_finite_part p.1 p.2
  have j:=(amplitude_to_one z).mul u
  have k:=(amplitude_log_error z).const_mul (logCoefficient (cpar z) (productPar lam z))
  apply (show Tendsto (fun x=>amplitude z x*(raw lam z x+logCoefficient (cpar z) (productPar lam z)*log (1-x))-
    logCoefficient (cpar z) (productPar lam z)*((amplitude z x-1)*log (1-x))) (𝓝[<]1)
    (𝓝 (finiteCoefficient (cpar z) (productPar lam z))) by simpa [raw] using j.sub k).congr'
  filter_upwards with x;dsimp [fieldShape];ring

theorem prefactored_normal {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Tendsto (fun x=>log (1-x)*(momentumShape lam z x-α lam z)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  let c:=cpar z;let q:=productPar lam z;let K:=logCoefficient c q
  have p:=physical_params lp zp
  have u:=actual_zero_balanced_finite_part p.1 p.2
  have n:=actual_strong_normal p.1 p.2
  have A:=amplitude_to_one z
  have X:Tendsto (fun x : ℝ=>x) (𝓝[<]1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:=(X.mul (amplitude_log_error z)).sub log_tail
  have C:=(log_tail.mul u).sub (log_squared_tail_no_div.const_mul K)
  have E:=(((A.mul X).mul n).const_mul 2).add (B.const_mul (2*K)) |>.add ((A.mul C).const_mul z)
  apply (show Tendsto (fun x : ℝ=>2*(amplitude z x*x*(log (1-x)*normalError c q x))+
    2*K*(x*((amplitude z x-1)*log (1-x))-(1-x)*log (1-x))+
    z*(amplitude z x*((1-x)*log (1-x)*(wave c q x+K*log (1-x))-K*((1-x)*log (1-x)^2))))
    (𝓝[<]1) (𝓝 0) by simpa using E).congr'
  filter_upwards with x
  dsimp [normalError,momentumShape,raw,first,α,c,q,K];ring

theorem physical_BF_trace {lam z μ : ℝ} (lp : 0<lam) (zp : 0≤z) (mp : 0<μ):
    RealWeyl.StrongBF (fun r=>log (r/μ)) (field lam z) (momentum lam z) (α lam z) (β lam z μ):=by
  constructor
  · have A:=(prefactored_finite lp zp).comp coordinate_to_boundary
    apply (show Tendsto (fun r=>fieldShape lam z (coordinate r)+
      logCoefficient (cpar z) (productPar lam z)*log (1-coordinate r)+α lam z*log μ) atTop
        (𝓝 (β lam z μ)) by simpa [β, Function.comp_def] using A.add (tendsto_const_nhds (x:=α lam z*log μ))).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [boundary_log_identity hr mp];dsimp [field,α];ring
  · -- Recover ordinary finite momentum first by the inverse logarithm.
    have L:Tendsto (fun x=>log (1-x)) (𝓝[<]1) atBot:=Real.tendsto_log_nhdsGT_zero.comp sub_to_positive_zero
    have N:=prefactored_normal lp zp
    have J:=N.mul (tendsto_inv_atBot_zero.comp L)
    have a:Tendsto (fun x=>momentumShape lam z x-α lam z) (𝓝[<]1) (𝓝 0):=by
      apply (show Tendsto (fun x=>log (1-x)*(momentumShape lam z x-α lam z)*(log (1-x))⁻¹) (𝓝[<]1) (𝓝 0) by
        simpa using J).congr'
      filter_upwards [L.eventually_ne_atBot 0] with x n;field_simp [n]
    have C:=((N.const_mul (-(1/2:ℝ))).sub (a.const_mul (log μ))).comp coordinate_to_boundary
    apply (show Tendsto (fun r=>-(1/2:ℝ)*(log (1-coordinate r)*(momentumShape lam z (coordinate r)-α lam z))-
        log μ*(momentumShape lam z (coordinate r)-α lam z)) atTop (𝓝 0) by simpa [Function.comp_def] using C).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [boundary_log_identity hr mp];dsimp [momentum];ring

#print axioms physical_BF_trace
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
