import AdS4CFT3.ThermalHairPolarDynamicActualMeromorphicWeyl
import AdS4CFT3.ThermalHairPolarWeylStrictDerivative

/-!
# Actual finite-hair simple real Robin roots on Dirichlet-free loci

The exact physical driven imaginary flux makes the full
positive-growing-half-plane Weyl response anti-Herglotz.
At a free ordinary real frequency its derivative is
strictly negative in real part. Consequently the true
Robin source determinant has a simple zero at every
source-free Robin mode for which the Dirichlet matrix
is invertible. At dark coincident Dirichlet/Robin roots
a separate multiplicity analysis is still necessary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem response_derivative_strict_negative (B:WeylBackground P) {a:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0):
    (deriv C.response (a:ℂ)).re<0:=by
  have ar:0<(a:ℂ).re:=ap
  have H:∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds ar)
  have dn:∀ᶠ z:ℂ in 𝓝 (a:ℂ),C.dirichletDet z≠0:=
    (C.dirichlet_analytic (a:ℂ) ar).continuousAt.eventually_ne D
  apply analytic_antiHerglotz_strict_derivative (C.response_analyticAt ar D) (C.response_real_on_free_axis B ap D)
  · filter_upwards [H.filter_mono nhdsWithin_le_nhds] with z hz
    intro im
    exact (neg_of_mul_neg_right (C.response_imaginary_sign B hz im.ne') im.le).le
  · have T: Tendsto (fun t:ℝ=>(a:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=
      (approach_ray_punctured a Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
    filter_upwards [T.eventually H,self_mem_nhdsWithin] with t h tp
    have e:0<((a:ℂ)+Complex.I*(t:ℂ)).im:=by simpa using tp
    exact neg_of_mul_neg_right (C.response_imaginary_sign B h e.ne') e.le
  · have T:=approach_ray_punctured a (1:ℂ) one_ne_zero
    filter_upwards [T.eventually (dn.filter_mono nhdsWithin_le_nhds),self_mem_nhdsWithin] with t h tp
    simp only [one_mul] at h
    rw [←Complex.ofReal_add]
    exact C.response_real_on_free_axis B (by linarith [show 0<t from tp])
      (by simpa only [Complex.ofReal_add] using h)

theorem robin_det_derivative_formula (B:WeylBackground P) {a κ:ℝ} (ap:0<a)
    (D:C.dirichletDet (a:ℂ)≠0) (R:C.robinDet κ (a:ℂ)=0):
    deriv (C.robinDet κ) (a:ℂ)= - C.dirichletDet (a:ℂ)*deriv C.response (a:ℂ):=by
  have A:AnalyticAt ℂ C.response (a:ℂ):=C.response_analyticAt ap D
  have B0:=C.dirichlet_analytic (a:ℂ) ap
  have dn:=B0.continuousAt.eventually_ne D
  have eq:C.response (a:ℂ)=(κ:ℂ):=by
    unfold response
    apply (div_eq_iff D).mpr
    unfold robinDet at R
    linear_combination -R
  have localEq:C.robinDet κ=ᶠ[𝓝 (a:ℂ)] fun z=>C.dirichletDet z*((κ:ℂ)-C.response z):=by
    filter_upwards [dn] with z n
    unfold robinDet response
    field_simp [n] <;> ring
  have J:=B0.differentiableAt.hasDerivAt.fun_mul (A.differentiableAt.hasDerivAt.const_sub (κ:ℂ))
  have T:=J.congr_of_eventuallyEq localEq
  rw [T.deriv,eq,sub_self,mul_zero,zero_add]
  ring

theorem actual_robin_simple_at_dirichlet_free_frequency (B:WeylBackground P) {a κ:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0) (R:RealRobinMode P κ (a:ℂ)):
    C.robinDet κ (a:ℂ)=0 ∧ deriv (C.robinDet κ) (a:ℂ)≠0:=by
  have root:=(C.robin_mode_iff B ap κ).mp R
  have neg:=C.response_derivative_strict_negative B ap D
  have ne:deriv C.response (a:ℂ)≠0:=by
    intro e;rw [e,Complex.zero_re] at neg;exact lt_irrefl _ neg
  refine ⟨root,?_⟩
  rw [C.robin_det_derivative_formula B ap D root]
  exact mul_ne_zero (neg_ne_zero.mpr D) ne

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_robin_simple_at_dirichlet_free_frequency
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
