import AdS4CFT3.ThermalRetarded
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Join the compact equation, exterior divergence equation and separated
spacetime wave equation for the actual thermal field. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

theorem power_smooth_at (p:ℂ){x:ℝ}(hx:0<x):ContDiffAt ℝ 2 (posPower p) x := by
  unfold posPower
  have C:ContDiffAt ℝ 2 (fun u:ℝ=>(Real.log u:ℂ)) x:=Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')
  exact (Complex.contDiff_exp (𝕜:=ℝ)).contDiffAt.comp x (contDiffAt_const.mul C)

theorem weight_smooth_at (p q:ℂ){u:ℝ}(hu:u∈Ioo 0 1): ContDiffAt ℝ 2 (radialWeight p q) u:=by
  have H:ContDiffAt ℝ 2 (fun v:ℝ=>1-v) u:=by fun_prop
  exact ((power_smooth_at p (sub_pos.mpr hu.2)).comp u H).mul (power_smooth_at q hu.1)

/-- A smooth Frobenius prefactor transports actual first and second jets. -/
theorem weighted_regular (p q:ℂ)(h:ℝ→ℂ)(h1:∀v∈Ioo 0 1,DifferentiableAt ℝ h v)
    {u:ℝ}(hu:u∈Ioo 0 1)(h2:DifferentiableAt ℝ (deriv h) u):
    DifferentiableAt ℝ (fun v=>radialWeight p q v*h v) u ∧
    DifferentiableAt ℝ (deriv (fun v=>radialWeight p q v*h v)) u:=by
  let W:=radialWeight p q
  have dW(v:ℝ)(hv:v∈Ioo 0 1):DifferentiableAt ℝ W v := (weight_smooth_at p q hv).differentiableAt (by norm_num)
  have ddW:DifferentiableAt ℝ (deriv W) u:=((weight_smooth_at p q hu).derivWithin (m:=1) (by norm_num)).differentiableAt_one
  have E:deriv (fun v=>W v*h v) =ᶠ[𝓝 u] fun v=>deriv W v*h v+W v*deriv h v:=by
    filter_upwards[isOpen_Ioo.mem_nhds hu] with v hv;exact ((dW v hv).hasDerivAt.fun_mul (h1 v hv).hasDerivAt).deriv
  exact ⟨(dW u hu).mul (h1 u hu),E.differentiableAt_iff.mpr ((ddW.mul (h1 u hu)).add ((dW u hu).mul h2))⟩

theorem thermal_exterior_solution {s xi:ℝ}{ω:ℂ}(hs:0<s)(hS:s<1)(hw:0<ω.im){r:ℝ}(hr:1<r):
    radialDiv ω (thermalMass s) (angularSpec xi) (fun q=>thermalField s xi ω (depth q)) r=0 :=by
  obtain ⟨A,B⟩:=upper_real_parts s xi ω
  have ha:0≤(aMode s xi ω).re:=by rw[A];linarith
  have hb:0<(bMode s xi ω).re:=by rw[B];linarith
  have R(v:ℝ)(hv:v∈Ioo 0 1):=weighted_regular (horizonExp ω) (betaMinus s) (eulerMode (aMode s xi ω) (bMode s xi ω) s) (fun t ht=>(euler_jets ha hb hs ht.1).1.differentiableAt) hv (euler_jets ha hb hs hv.1).2.differentiableAt
  rw[exterior_compact_KG ω (thermalMass s) (angularSpec xi) (thermalField s xi ω) (fun v hv=>(R v hv).1) hr (R _ (outside hr).2).2,thermal_compact_solution hs hS hw (outside hr).2,mul_zero]

theorem thermal_spacetime_solution {s xi:ℝ}{ω:ℂ}(hs:0<s)(hS:s<1)(hw:0<ω.im)(t:ℝ){r:ℝ}(hr:1<r):
    waveDiv (thermalMass s) (fun t q=>phase ω t*thermalField s xi ω (depth q))
      (fun t q=> -(angularSpec xi:ℂ)*(phase ω t*thermalField s xi ω (depth q))) t r=0 :=by
  rw[separation,thermal_exterior_solution hs hS hw hr,mul_zero]

#print axioms thermal_spacetime_solution
end
end AdS4CFT3.Scalar.Thermal
