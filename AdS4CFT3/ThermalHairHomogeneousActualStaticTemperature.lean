import AdS4CFT3.ThermalHairHomogeneousActualStaticMetric
import AdS4CFT3.ThermalHairHomogeneousStaticGravityRadialSlope
import AdS4CFT3.ThermalHairHomogeneousStaticBlackeningDerivativeTip
import AdS4CFT3.ThermalHairHomogeneousStaticHorizonForceBalance

/-!
# True static fixed-coordinate and moving-tip Hawking-temperature variation

The original areal lapse and blackening solution has
a genuine finite limit of D f' + D F' ρ. The extra
moving-horizon term is K'_H δR, with K=D F' and the
true background radial slope computed independently
from Einstein's redshift equation. Thus for independent
static controls (a,J), δR=2J/(kR),
    δk = k ρ_H − 2γ R k p_H a
             + (k/R−k l+2D_H/R²) δR.
In particular fixed temperature is not fixed radius.
This is the precise linearized temperature readout.
Actual differentiability of a nonlinear family along
the horizon is a separate standard hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualStaticGravityVariation (P:PhysicalWeylProblem) (J:ℂ) (v ρ:ℝ→ℂ) (r:ℝ):ℂ:=
  realLift P.d r*deriv (actualStaticBlackeningVariation P J v) r+
    (actualGravityProfile P r:ℂ)*ρ r

theorem actual_gravity_profile_tip {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (actualGravityProfile P) (𝓝[>]P.R) (𝓝 k):=by
  obtain ⟨S,Z⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have E:=Z.sub (((I.mul (T.scalarTip.pow 2)).mul S).const_mul (2*P.g))
  simp only [mul_zero,sub_zero] at E
  apply E.congr'
  filter_upwards with r
  unfold actualGravityProfile
  ring

theorem ActualStaticMetricSolution.actual_blackening_variation_derivative_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ} {v ρ:ℝ→ℂ} (H:ActualStaticMetricSolution P a J α β uH v ρ):
    let fH:= -2*J/((P.R:ℂ)*(d₀:ℂ))
    Tendsto (deriv (actualStaticBlackeningVariation P J v)) (𝓝[>]P.R)
      (𝓝 (-fH/(P.R:ℂ)-fH*(l:ℂ)-2*(P.g:ℂ)*(P.R:ℂ)*(B₀:ℂ)*a)):=by
  let G:=actual_homogeneous_background B
  have F:=actual_static_blackening_variation_tip B T H.scalar
  have V:Tendsto v (𝓝[>]P.R) (𝓝 a):=H.scalar.volterra.horizon ▸
    H.scalar.volterra.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have pot:Tendsto (realLift P.b) (𝓝[>]P.R) (𝓝 (B₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.potentialTip
  have dp:Tendsto (fun r=>deriv (realLift P.d) r/realLift P.d r) (𝓝[>]P.R) (𝓝 (l:ℂ)):=by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp T.density).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have D:DifferentiableAt ℝ P.d r:=by
      simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.lapse r hr)).differentiableAt
    rw [show deriv (realLift P.d) r=((deriv P.d r:ℝ):ℂ) from D.hasDerivAt.ofReal_comp.deriv]
    simp only [Function.comp_apply,realLift,Complex.ofReal_div]
  obtain ⟨S,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have st:Tendsto (realLift P.s) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r:ℝ=>(P.s r:ℂ)) (𝓝[>]P.R) (𝓝 0)
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp S
  have dt:Tendsto (realLift P.d) (𝓝[>]P.R) (𝓝 (d₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.lapseTip
  have black0:Tendsto (black (realLift P.d) (realLift P.s)) (𝓝[>]P.R) (𝓝 0):=by
    have E:=st.div dt (Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne')
    simp only [zero_div] at E
    exact E.congr' (Eventually.of_forall (fun _=>rfl))
  have L:=actual_static_lapse_gradient_tip T H.scalarTip
  have Ltip:Tendsto (deriv ρ) (𝓝[>]P.R) (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*uH)):=by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (H.constraints.density r hr).deriv.symm
  exact static_blackening_derivative_regular_limit G H.constraints F dp black0 Ltip pot V

theorem ActualStaticMetricSolution.actual_fixed_coordinate_gravity_variation_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ} {v ρ:ℝ→ℂ} (H:ActualStaticMetricSolution P a J α β uH v ρ):
    let fH:= -2*J/((P.R:ℂ)*(d₀:ℂ))
    Tendsto (actualStaticGravityVariation P J v ρ) (𝓝[>]P.R)
      (𝓝 ((d₀:ℂ)*(-fH/(P.R:ℂ)-fH*(l:ℂ)-2*(P.g:ℂ)*(P.R:ℂ)*(B₀:ℂ)*a)+(k:ℂ)*ρ P.R)):=by
  have D:Tendsto (realLift P.d) (𝓝[>]P.R) (𝓝 (d₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.lapseTip
  have K:Tendsto (fun r=>(actualGravityProfile P r:ℂ)) (𝓝[>]P.R) (𝓝 (k:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_gravity_profile_tip B T)
  have L:Tendsto ρ (𝓝[>]P.R) (𝓝 (ρ P.R)):=H.lapseCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (D.mul (H.actual_blackening_variation_derivative_tip B T)).add (K.mul L)

def actualMovingGravityVariation (P:PhysicalWeylProblem) (k d₀ l:ℝ) (J a:ℂ) (ρH:ℂ) (p₀:ℝ):ℂ:=
  (k:ℂ)*ρH-2*(P.g:ℂ)*(P.R:ℂ)*(k:ℂ)*(p₀:ℂ)*a+
    ((k/P.R-k*l+2*d₀/P.R^2:ℝ):ℂ)*(2*J/((k:ℂ)*(P.R:ℂ)))

theorem ActualStaticMetricSolution.actual_moving_gravity_variation_readout
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ} {v ρ:ℝ→ℂ} (H:ActualStaticMetricSolution P a J α β uH v ρ):
    Tendsto (fun r=>actualStaticGravityVariation P J v ρ r+
      ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*J/((k:ℂ)*(P.R:ℂ)))) (𝓝[>]P.R)
      (𝓝 (actualMovingGravityVariation P k d₀ l J a (ρ P.R) p₀)):=by
  have L:=H.actual_fixed_coordinate_gravity_variation_tip B T
  have V:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_gravity_profile_radial_slope_tip B T)
  have E:=L.add (V.mul_const (2*J/((k:ℂ)*(P.R:ℂ))))
  unfold actualMovingGravityVariation
  have force:=congrArg (fun x:ℝ=>(x:ℂ)) (actual_horizon_KG_force_balance B T)
  push_cast at force
  have Eforce:(B₀:ℂ)=(k:ℂ)*(p₀:ℂ)/(d₀:ℂ):=by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne')).mpr
    linear_combination force
  have EQ:(d₀:ℂ)*(-(-2*J/((P.R:ℂ)*(d₀:ℂ)))/(P.R:ℂ)-
        (-2*J/((P.R:ℂ)*(d₀:ℂ)))*(l:ℂ)-2*(P.g:ℂ)*(P.R:ℂ)*(B₀:ℂ)*a)+
        (k:ℂ)*ρ P.R+((2*d₀/P.R^2-2*k*l:ℝ):ℂ)*(2*J/((k:ℂ)*(P.R:ℂ)))=
      (k:ℂ)*ρ P.R-2*(P.g:ℂ)*(P.R:ℂ)*(k:ℂ)*(p₀:ℂ)*a+
        ((k/P.R-k*l+2*d₀/P.R^2:ℝ):ℂ)*(2*J/((k:ℂ)*(P.R:ℂ))):=by
    rw [Eforce]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr T.radius.ne',Complex.ofReal_ne_zero.mpr T.gravity.ne',
      Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne'] <;> ring
  rw [EQ] at E
  exact E.congr' (Eventually.of_forall (fun _=>rfl))

#print axioms ActualStaticMetricSolution.actual_moving_gravity_variation_readout
end AdS4CFT3.Scalar.Thermal.Homogeneous
