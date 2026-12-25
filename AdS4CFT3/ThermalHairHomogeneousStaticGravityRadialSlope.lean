import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedSolution

/-!
# True radial derivative of the temperature speed at a finite-hair hyperbolic tip

For the areal geometry S=D F and the actual Schur
redshift Z=S'+S(log D)', the radial surface-gravity
profile is K=D F'=Z−2γ r p² S. Its derivative follows
from the original Einstein redshift, speed and
density equations. The regular finite-hair limit is
K'_H=2 d_H/R²−2 k l_H, with l_H=γ R p_H². This
is precisely the moving-tip contribution to the
variation of the physical Hawking temperature; it
must not be omitted by evaluating only at fixed r.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualGravityProfile (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  P.Z r-2*P.g*r*(P.p r)^2*P.s r

theorem real_background_redshift_derivative {P:PhysicalWeylProblem} (B:WeylBackground P)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt P.Z (2*(P.d r+P.s r)/r^2-2*P.g*(P.p r)^2*P.s r) r:=by
  simpa [realLift,redshiftJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_div] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.redshift r hr)

theorem real_background_density_identification {P:PhysicalWeylProblem} (B:WeylBackground P)
    {r:ℝ} (hr:P.R<r):
    deriv P.d r/P.d r=P.g*r*(P.p r)^2:=by
  have d:HasDerivAt P.d (P.d r*P.g*r*(P.p r)^2) r:=by
    simpa [realLift,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.lapse r hr)
  rw [d.deriv]
  field_simp [B.lapse r hr]

theorem actual_background_density_tip_identification
    {P:PhysicalWeylProblem} (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    l=P.g*P.R*p₀^2:=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have H:=(I.const_mul P.g).mul (T.scalarTip.pow 2)
  apply tendsto_nhds_unique T.density (H.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (real_background_density_identification B hr).symm

theorem actualGravityProfile_eq_physical_normal
    {P:PhysicalWeylProblem} (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    actualGravityProfile P r=P.d r*deriv (fun t=>P.s t/P.d t) r:=by
  have D:HasDerivAt P.d (deriv P.d r) r:=by
    have H:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.lapse r hr)
    have E:DifferentiableAt ℝ P.d r:=by
      simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H.differentiableAt
    exact E.hasDerivAt
  have S:HasDerivAt P.s (deriv P.s r) r:=by
    have H:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.speed r hr)
    have E:DifferentiableAt ℝ P.s r:=by
      simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H.differentiableAt
    exact E.hasDerivAt
  have e:=(S.fun_div D (B.lapse r hr)).deriv
  rw [e]
  unfold actualGravityProfile
  rw [StaticFrequency.real_redshift_from_constraint_geometry B.geom hr (B.lapse r hr)]
  have Dens:=real_background_density_identification B hr
  field_simp [B.lapse r hr] at Dens ⊢
  rw [Dens]
  ring

theorem actual_gravity_profile_jet
    {P:PhysicalWeylProblem} (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    HasDerivAt (actualGravityProfile P)
      (2*(P.d r+P.s r)/r^2-2*P.g*(P.p r)^2*P.s r-
        2*P.g*((P.p r)^2*P.s r+r*(2*P.p r*deriv P.p r)*P.s r+
          r*(P.p r)^2*deriv P.s r)) r:=by
  have Z:=real_background_redshift_derivative B hr
  have SD:DifferentiableAt ℝ P.s r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.speed r hr)).differentiableAt
  have PD:DifferentiableAt ℝ P.p r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)).differentiableAt
  have E:=(((hasDerivAt_id' r).fun_mul (PD.hasDerivAt.pow 2)).fun_mul SD.hasDerivAt).const_mul (2*P.g)
  convert Z.fun_sub E using 1
  · funext t
    unfold actualGravityProfile
    simp only [Pi.pow_apply]
    ring
  · simp only [Pi.pow_apply]
    ring

theorem actual_gravity_profile_radial_slope_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (deriv (actualGravityProfile P)) (𝓝[>]P.R) (𝓝 (2*d₀/P.R^2-2*k*l)):=by
  obtain ⟨S,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have A:=((T.lapseTip.add S).const_mul 2).div (I.pow 2) (pow_ne_zero 2 T.radius.ne')
  have Q:=((T.scalarTip.pow 2).mul S).const_mul (2*P.g)
  have C:=(T.scalarTip.pow 2).mul S
  have D:=((I.mul ((T.scalarTip.const_mul 2).mul T.scalarNormal)).mul S)
  have E:=((I.mul (T.scalarTip.pow 2)).mul T.normalSpeed)
  have L:=(A.sub Q).sub (((C.add D).add E).const_mul (2*P.g))
  simp only [add_zero,mul_zero,zero_mul,sub_zero,zero_add] at L
  have h:=actual_background_density_tip_identification B T
  rw [show 2*d₀/P.R^2-2*P.g*(P.R*p₀^2*k)=2*d₀/P.R^2-2*k*l by rw [h]; ring] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(actual_gravity_profile_jet B hr).deriv]
  simp only [Pi.div_apply]
  ring

#print axioms actualGravityProfile_eq_physical_normal
#print axioms actual_gravity_profile_radial_slope_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
