import AdS4CFT3.ThermalHairPolarDynamicUVWeightedBound

/-!
# BF boundary power correction remains zero in the Dirichlet sector

The old diagonal shift establishes the true asymptotic energy
cancellation for arbitrary normalizable BF response beta and
vanishing logarithmic scalar source. The new finite-hair shift
is allowed only if its additional full quadratic tends to
zero. The factor r³ in the nonlinear b correction is exactly
balanced by the squared BF response scale, and the mixed r
term has a further r^-1/2 suppression.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex ComplexConjugate Real
open scoped Topology

def bfResponseWeight (W:ℝ→ℂ) (r:ℝ):ℂ:=((r^(3/2:ℝ):ℝ):ℂ)*W r

theorem corrected_shift_delta_uv_zero {a c b:ℝ→ℝ} {A C:ℝ}
    {X W:ℝ→ℂ} {x beta:ℂ}
    (al:Tendsto a atTop (𝓝 A)) (cl:Tendsto c atTop (𝓝 C))
    (bl:Tendsto b atTop (𝓝 0))
    (xl:Tendsto X atTop (𝓝 x))
    (wl:Tendsto (bfResponseWeight W) atTop (𝓝 beta)):
    Tendsto (fun r=>twoPotential (a r/r) (r*c r) (r^3*b r) (X r) (W r))
      atTop (𝓝 0):=by
  let Y:=bfResponseWeight W
  have xNorm:=Complex.continuous_normSq.continuousAt.tendsto.comp xl
  have yNorm:=Complex.continuous_normSq.continuousAt.tendsto.comp wl
  have crosslim:Tendsto (fun r=>(conj (X r)*Y r).re) atTop (𝓝 (conj x*beta).re):=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((Complex.continuous_conj.continuousAt.tendsto.comp xl).mul wl)
  have ar:Tendsto (fun r=>a r/r) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using al.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have cr:Tendsto (fun r=>r^(-(1/2:ℝ))*c r) atTop (𝓝 0):=by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).mul cl
  have q:Tendsto (fun r=>a r/r*normSq (X r)+
    2*(r^(-(1/2:ℝ))*c r)*(conj (X r)*Y r).re+b r*normSq (Y r))
    atTop (𝓝 0):=by
    simpa only [zero_mul,mul_zero,add_zero,Function.comp_apply,Y] using
      ((ar.mul xNorm).add ((cr.const_mul 2).mul crosslim)).add (bl.mul yNorm)
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  have h:r^(-(1/2:ℝ))*r^(3/2:ℝ)=r:=by
    rw [←Real.rpow_add rp];norm_num
  have h2:(r^(3/2:ℝ))^2=r^3:=by
    rw [←Real.rpow_mul_natCast rp.le];norm_num
  unfold twoPotential
  dsimp [Y,bfResponseWeight]
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  linear_combination
    (2*c r*((X r).re*(W r).re+(X r).im*(W r).im))*h+
      (b r*normSq (W r))*h2

theorem corrected_shift_horizon_zero {R:ℝ} {a c b:ℝ→ℝ} {A C B:ℝ}
    {X W:ℝ→ℂ}
    (al:Tendsto a (𝓝[>]R) (𝓝 A))
    (cl:Tendsto c (𝓝[>]R) (𝓝 C))
    (bl:Tendsto b (𝓝[>]R) (𝓝 B))
    (xl:Tendsto X (𝓝[>]R) (𝓝 0))
    (wl:Tendsto W (𝓝[>]R) (𝓝 0)):
    Tendsto (fun r=>twoPotential (a r) (c r) (b r) (X r) (W r))
      (𝓝[>]R) (𝓝 0):=by
  have xNorm:=Complex.continuous_normSq.continuousAt.tendsto.comp xl
  have wNorm:=Complex.continuous_normSq.continuousAt.tendsto.comp wl
  have crosslim:=Complex.continuous_re.continuousAt.tendsto.comp
      ((Complex.continuous_conj.continuousAt.tendsto.comp xl).mul wl)
  unfold twoPotential
  simpa using ((al.mul xNorm).add ((cl.const_mul 2).mul crosslim)).add (bl.mul wNorm)

#print axioms corrected_shift_delta_uv_zero
#print axioms corrected_shift_horizon_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
