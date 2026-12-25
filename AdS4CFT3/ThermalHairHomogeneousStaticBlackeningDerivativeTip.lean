import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction

/-!
# Regular blackening derivative at the genuine static moving horizon

The original static angular Einstein row gives the
normal derivative directly, without differentiating a
pointwise asymptotic expansion:
  f'=-f/r-f(log D)'-Fρ'-2γ r b v.
Since F→0, the normalized lapse variation has a finite
derivative, and all other coefficients are regular,
the precise horizon limit is
  f'_H=−f_H(1/R+l)−2γ R B₀ a.
This is the static temperature input, including the
independent conserved thermal charge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem static_blackening_derivative_from_angular
    {R:ℝ} {γ:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (H:StaticArealConstraintRows R γ d s p b f ρ v u)
    {r:ℝ} (hr:R<r):
    deriv f r= -f r/(r:ℂ)-f r*(deriv d r/d r)-black d s r*deriv ρ r-2*γ*(r:ℂ)*b r*v r:=by
  have E:=H.angular r hr
  field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne']
  linear_combination E

theorem static_blackening_derivative_regular_limit
    {R:ℝ} {γ:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (H:StaticArealConstraintRows R γ d s p b f ρ v u)
    {fH l bH a ρ1:ℂ}
    (F:Tendsto f (𝓝[>]R) (𝓝 fH))
    (density:Tendsto (fun r=>deriv d r/d r) (𝓝[>]R) (𝓝 l))
    (black0:Tendsto (black d s) (𝓝[>]R) (𝓝 0))
    (lapse:Tendsto (deriv ρ) (𝓝[>]R) (𝓝 ρ1))
    (pot:Tendsto b (𝓝[>]R) (𝓝 bH))
    (V:Tendsto v (𝓝[>]R) (𝓝 a)):
    Tendsto (deriv f) (𝓝[>]R) (𝓝 (-fH/(R:ℂ)-fH*l-2*γ*(R:ℂ)*bH*a)):=by
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have E:=(((F.neg.div I (Complex.ofReal_ne_zero.mpr G.radius.ne')).sub (F.mul density)).sub
    (black0.mul lapse)).sub (((I.const_mul (2*γ)).mul pot).mul V)
  have L:Tendsto (fun r=> -f r/(r:ℂ)-f r*(deriv d r/d r)-black d s r*deriv ρ r-2*γ*(r:ℂ)*b r*v r)
      (𝓝[>]R) (𝓝 (-fH/(R:ℂ)-fH*l-2*γ*(R:ℂ)*bH*a)):=by
    simpa only [Pi.div_apply,zero_mul,sub_zero] using E
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (static_blackening_derivative_from_angular G H hr).symm

#print axioms static_blackening_derivative_regular_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
