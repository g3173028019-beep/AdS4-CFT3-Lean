import AdS4CFT3.ThermalHairPolarDynamicActualWeylSimpleRobin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local motion of an actual Dirichlet-free Robin eigenfrequency with the real coupling

At an actual real growing Robin root away from a Dirichlet
determinant zero, the physical Weyl derivative is strictly
negative, hence the inverse function theorem produces an
actual local physical root branch as κ changes. Its initial
slope is 1/χ′<0. This gives local spectral flow, not a
claim that the branch continues through dark or static
singularities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_local_robin_spectral_flow (B:WeylBackground P) {a κ:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0) (R:RealRobinMode P κ (a:ℂ)):
    ∃r:ℝ→ℝ,r κ=a ∧
      HasStrictDerivAt r ((deriv C.response (a:ℂ)).re)⁻¹ κ ∧
      ((deriv C.response (a:ℂ)).re)⁻¹<0 ∧
      (∀ᶠ c:ℝ in 𝓝 κ,0<r c∧RealRobinMode P c (r c:ℂ)):=by
  let χ:=fun r:ℝ=>(C.response (r:ℂ)).re
  let d:ℝ:=(deriv C.response (a:ℂ)).re
  have dp:d<0:=C.response_derivative_strict_negative B ap D
  have A:AnalyticAt ℂ C.response (a:ℂ):=C.response_analyticAt ap D
  have smooth:ContDiffAt ℂ 1 C.response (a:ℂ):=A.contDiffAt
  have J:HasStrictDerivAt χ d a:=(smooth.hasStrictDerivAt_deriv (by norm_num)).real_of_complex
  have ea:C.response (a:ℂ)=(κ:ℂ):=
    (real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B ap).mpr D) (C.response_solved ap D)).mp R
  have h:χ a=κ:=by dsimp [χ];rw [ea,Complex.ofReal_re]
  let r:=J.localInverse χ d a dp.ne
  have center:r κ=a:=by
    have e:=J.eventually_left_inverse dp.ne
    have p:=e.self_of_nhds
    change r (χ a)=a at p
    simpa only [h] using p
  have der:HasStrictDerivAt r d⁻¹ κ:=by
    have E:=J.to_localInverse dp.ne
    simpa only [h] using E
  have T:Tendsto r (𝓝 κ) (𝓝 a):=by simpa only [center] using der.hasDerivAt.continuousAt.tendsto
  have dn:∀ᶠ z:ℂ in 𝓝 (a:ℂ),C.dirichletDet z≠0:=(C.dirichlet_analytic _ ap).continuousAt.eventually_ne D
  have E:∀ᶠ c:ℝ in 𝓝 κ,χ (r c)=c:=by
    have H:=J.eventually_right_inverse dp.ne
    simpa only [h] using H
  refine ⟨r,center,der,inv_lt_zero'.mpr dp,?_⟩
  filter_upwards [T.eventually (Ioi_mem_nhds ap),
    (Complex.continuous_ofReal.continuousAt.tendsto.comp T).eventually dn,E] with c cp det val
  have free:DirichletFree P (r c:ℂ):=(C.dirichlet_free_iff B cp).mpr det
  have response:C.response (r c:ℂ)=(c:ℂ):=by
    apply Complex.ext
    · exact val
    · exact C.response_real_on_free_axis B cp det
  exact ⟨cp,(real_robin_mode_iff_weyl B.mupos free (C.response_solved cp det)).mpr response⟩

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_local_robin_spectral_flow
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
