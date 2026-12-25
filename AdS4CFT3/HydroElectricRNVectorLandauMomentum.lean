import AdS4CFT3.HydroElectricRNVectorMomentumCutoff
/-!
# The normalizable driven solution carries no independent Landau momentum

Compute the actual finite-radius off-diagonal extrinsic stress and take
the holographic limit. The geometric pressure-gradient contribution is
present at finite radius. A residual free boost would instead leave a
nonzero finite mixed boundary momentum and cannot be hidden in the
integration constants of the regular charge vector.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
open Physical

def reading (q h p ν A r:ℝ):ℝ:=
  -2*r^3*deriv (mixedK r (equilibrium q h r) (deriv (equilibrium q h) r)
    (number q h) p ν A (metric q h ν A r) (deriv (metric q h ν A) r)) 0

theorem remaining_terms {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (p ν A:ℝ):
    let f:=Tensor.black (q^2) (h/r);let n:=number q h
    reading q h p ν A r=
      -n*drive q h ν A*b q h r/Real.sqrt f-
        slope r n p ν/(f*Real.sqrt f):=by
  dsimp only;have rp:=hp.trans hr
  let f:=Tensor.black (q^2) (h/r)
  have fp:0<f:=Tensor.black_positive hot
    ⟨(div_pos hp rp).le,(div_lt_one rp).mpr hr⟩
  have up:0<equilibrium q h r:=by rw [lapse_match rp];exact Equation.exterior_positive hot hp hr
  have U:equilibrium q h r=r^2*f:=lapse_match rp q h
  have n:Real.sqrt (r^2*f)=r*Real.sqrt f:=by rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  unfold reading;rw [(true_normal_variation rp up ..).deriv,(metric_jets hot hp hr ν A).1,(metric_derivative hot hp hr.le).deriv,U,n]
  unfold metric component H
  change -2*r^3*((-(A+(A+drive q h ν A*(2*r*j q h r-number q h*b q h r/r^2)))+
    slope r (number q h) p ν/(r^2*f)+2*(r*A+drive q h ν A*(r^2*j q h r))/r)/(2*(r*Real.sqrt f)))= -number q h*drive q h ν A*b q h r/Real.sqrt f-slope r (number q h) p ν/(f*Real.sqrt f)
  field_simp [rp.ne',fp.ne',(Real.sqrt_pos_of_pos fp).ne'] <;>ring

theorem cutoff_potential_limit {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν A:ℝ):
    Tendsto (reading q h p ν A) atTop (𝓝 0):=by
  let f:=fun r:ℝ=>Tensor.black (q^2) (h/r)
  have C:Continuous (Tensor.black (q^2)):=by unfold Tensor.black;fun_prop
  have F:Tendsto f atTop (𝓝 1):=by
    simpa [f,Tensor.black,Function.comp_def] using (C.tendsto 0).comp (toward_boundary h)
  have S:Tendsto (fun r=>Real.sqrt (f r)) atTop (𝓝 1):=by
    change Tendsto ((fun x:ℝ=>Real.sqrt x) ∘ f) atTop (𝓝 1)
    simpa only [Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp F
  have X:=toward_boundary (1:ℝ);have Y:=toward_boundary p
  have g:Tendsto (fun r:ℝ=>slope r (number q h) p ν) atTop (𝓝 0):=by
    have Q:=Y.sub ((X.pow 2).const_mul (number q h*ν/2))
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at Q
    apply Q.congr';filter_upwards with r;unfold slope;ring
  have B:=(source_limits (h:=h) hot).1
  have T₁:=((B.const_mul (-number q h*drive q h ν A)).div S one_ne_zero)
  have T₂:=g.div (F.mul S) (by norm_num)
  have L:=T₁.sub T₂
  simp only [mul_zero,zero_div,sub_zero] at L
  apply L.congr';filter_upwards [eventually_gt_atTop h] with r hr
  exact (remaining_terms hot hp hr p ν A).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
