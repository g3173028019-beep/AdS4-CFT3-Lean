import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction
import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints

/-!
# Actual static integration charge and moving-horizon thermal first law

The independently conserved static areal charge has the exact
regular-horizon readout J=-R D_H deltaF_H/2, since the scalar
background momentum vanishes at a nonextremal tip. A genuine
moving-horizon tangent must satisfy deltaF_H=-F'_H deltaR;
the actual speed derivative has k=D_H F'_H. Therefore

    J = k R deltaR/2.

With the standard AdS4 mass normalization Vol(Sigma)/(4 pi G)
and the Bekenstein–Hawking entropy area input, this is precisely
T deltaS. A fixed-horizon-radius static tangent is the homogeneous
J=0 scalar Jacobi problem, but fixed temperature need not imply
fixed radius. This explains physically the independent static
thermal charge excluded by the nonstatic momentum constraint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_charge_horizon_readout {R:ℝ} {γ J dH pH vH fH:ℂ}
    {d s p f v:ℝ→ℂ}
    (D:Tendsto d (𝓝[>]R) (𝓝 dH))
    (S:Tendsto s (𝓝[>]R) (𝓝 0))
    (P:Tendsto p (𝓝[>]R) (𝓝 pH))
    (V:Tendsto v (𝓝[>]R) (𝓝 vH))
    (F:Tendsto f (𝓝[>]R) (𝓝 fH))
    (charge:∀r>R,staticArealCharge γ d s p f v r=J):
    J= -(R:ℂ)*dH*fH/2:=by
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have term:=((I.neg.mul D).mul F).div_const 2
  have load:=(((I.pow 2).mul S).mul P).mul V
  have L:Tendsto (staticArealCharge γ d s p f v) (𝓝[>]R) (𝓝 (-(R:ℂ)*dH*fH/2)):=by
    change Tendsto (fun r:ℝ=>-(r:ℂ)*d r*f r/2-γ*((r:ℂ)^2*s r*p r*v r)) _ _
    simpa only [Pi.neg_apply,mul_zero,zero_mul,sub_zero] using term.sub (load.const_mul γ)
  have Q:Tendsto (staticArealCharge γ d s p f v) (𝓝[>]R) (𝓝 J):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (charge r hr).symm)
  exact tendsto_nhds_unique Q L

theorem moving_simple_horizon_tangent {R t:ℝ}
    {F:ℝ×ℝ→ℝ} {rH:ℝ→ℝ}
    (r0:rH t=R) {δr Ft Fr:ℝ}
    (parameter:HasDerivAt rH δr t)
    (joint:HasFDerivAt F
      (Ft • ContinuousLinearMap.fst ℝ ℝ ℝ+Fr • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,R))
    (horizon:∀ᶠ x in 𝓝 t,F (x,rH x)=0):
    Ft+Fr*δr=0:=by
  have curve:HasDerivAt (fun x:ℝ=>(x,rH x)) (1,δr) t:=
    (hasDerivAt_id' t).prodMk parameter
  have joint':HasFDerivAt F
      (Ft • ContinuousLinearMap.fst ℝ ℝ ℝ+Fr • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,rH t):=by
    rw [r0]
    exact joint
  have H:(fun x=>F (x,rH x))=ᶠ[𝓝 t](fun _:ℝ=>(0:ℝ)):=horizon
  have j:=(joint'.comp_hasDerivAt t curve).congr_of_eventuallyEq H.symm
  have D:HasDerivAt (fun _:ℝ=>(0:ℝ)) 0 t:=hasDerivAt_const t 0
  have e:=j.unique D
  simpa [smul_eq_mul] using e

theorem actual_moving_horizon_static_charge
    {R k dH δR:ℝ} {γ J:ℂ} {pH vH:ℂ} {d s p f v:ℝ→ℂ}
    (dn:dH≠0)
    (D:Tendsto d (𝓝[>]R) (𝓝 (dH:ℂ)))
    (S:Tendsto s (𝓝[>]R) (𝓝 0))
    (P:Tendsto p (𝓝[>]R) (𝓝 pH))
    (V:Tendsto v (𝓝[>]R) (𝓝 vH))
    (F:Tendsto f (𝓝[>]R) (𝓝 ((-(k/dH)*δR:ℝ):ℂ)))
    (charge:∀r>R,staticArealCharge γ d s p f v r=J):
    J=((k*R*δR/2:ℝ):ℂ):=by
  rw [actual_static_charge_horizon_readout D S P V F charge]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr dn] <;> ring

theorem actual_nonextremal_static_charge_zero_iff_fixed_radius
    {R k δR:ℝ} (Rp:0<R) (kp:0<k) {J:ℂ}
    (H:J=((k*R*δR/2:ℝ):ℂ)):
    J=0↔δR=0:=by
  rw [H,Complex.ofReal_eq_zero]
  constructor
  · intro e
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (by norm_num))).resolve_left (mul_pos kp Rp).ne'
  · intro e
    rw [e,mul_zero,zero_div]

def staticThermalEnergyScale (vol G:ℝ):ℝ:=vol/(4*Real.pi*G)
def staticHawkingTemperature (k:ℝ):ℝ:=k/(4*Real.pi)
def staticHorizonEntropyDerivative (vol G R δR:ℝ):ℝ:=vol*R*δR/(2*G)

theorem actual_static_thermal_entropy_derivative {vol G R δR:ℝ} (gn:G≠0):
    HasDerivAt (fun t:ℝ=>vol*(R+t*δR)^2/(4*G))
      (staticHorizonEntropyDerivative vol G R δR) 0:=by
  have J:=(((hasDerivAt_id' (0:ℝ)).mul_const δR).const_add R).pow 2
  apply ((J.const_mul vol).div_const (4*G)).congr_deriv
  unfold staticHorizonEntropyDerivative
  simp <;> ring

theorem actual_static_charge_thermal_first_law
    {vol G k R δR:ℝ} (gn:G≠0) {J:ℂ}
    (H:J=((k*R*δR/2:ℝ):ℂ)):
    staticThermalEnergyScale vol G*J.re=
      staticHawkingTemperature k*staticHorizonEntropyDerivative vol G R δR:=by
  rw [H,Complex.ofReal_re]
  unfold staticThermalEnergyScale staticHawkingTemperature staticHorizonEntropyDerivative
  field_simp [gn,Real.pi_ne_zero] <;> ring

#print axioms actual_moving_horizon_static_charge
#print axioms actual_static_charge_thermal_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
