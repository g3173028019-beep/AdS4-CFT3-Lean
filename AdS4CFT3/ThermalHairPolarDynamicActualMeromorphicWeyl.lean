import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource
import AdS4CFT3.ThermalHairPolarWeylMeromorphicLocal

/-!
# Actual visible scalar poles of the real-growing incoming source

The analytic matrix entries belong to an actual incoming
basis. Every positive-real singular Dirichlet frequency
has locally a removable scalar readout or a simple pole
with a positive residue. The possible dark Dirichlet modes
are not discarded: determinant singularities at which
both source rows lose rank remain genuine physical
boundary-value questions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem numerator_nonzero_offaxis (B:WeylBackground P) {z:ℂ}
    (h:0<z.re) (zi:z.im≠0):C.scalarNumerator z≠0:=by
  intro E
  have V:=C.response_imaginary_sign B h zi
  unfold response at V
  simp [E] at V

theorem numerator_zeros_isolated (B:WeylBackground P):
    ∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠]z,C.scalarNumerator y≠0:=by
  apply growth_halfplane_isolated C.numerator_analytic (a:=1+Complex.I)
  · norm_num
  · apply C.numerator_nonzero_offaxis B <;> norm_num

theorem nonzero_germ_of_isolated {f:ℂ→ℂ} {z:ℂ}
    (iso:∀ᶠ y in 𝓝[≠]z,f y≠0):¬∀ᶠ y in 𝓝 z,f y=0:=by
  intro H
  obtain ⟨y,h,n⟩:=((H.filter_mono nhdsWithin_le_nhds).and iso).exists
  exact n h

theorem actual_visible_pole_classification (B:WeylBackground P) {a:ℝ} (ha:0<a)
    (root:C.dirichletDet (a:ℂ)=0):
    (∃G:ℂ→ℂ,AnalyticAt ℂ G (a:ℂ)∧∀ᶠ z in 𝓝[≠](a:ℂ),C.response z=G z)∨
    (∃g:ℂ→ℂ,AnalyticAt ℂ g (a:ℂ) ∧ 0<(g (a:ℂ)).re ∧ (g (a:ℂ)).im=0 ∧
      (∀ᶠ z in 𝓝[≠](a:ℂ),C.response z=g z/(z-(a:ℂ))) ∧
      Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[<]a) atBot):=by
  have h:0<(a:ℂ).re:=ha
  have A:=C.dirichlet_analytic (a:ℂ) h
  have N:=C.numerator_analytic (a:ℂ) h
  have iso:=C.dirichlet_zeros_isolated B (a:ℂ) h
  have hp:∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re:=Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds h)
  have S:∀ᶠ z:ℂ in 𝓝[≠](a:ℂ),0<z.im→(C.response z).im≤0:=by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with z hz
    intro im
    have e:=C.response_imaginary_sign B hz im.ne'
    exact (neg_of_mul_neg_right e im.le).le
  have R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(C.response ((a:ℂ)+(t:ℂ))).im=0:=by
    have T:=approach_ray_punctured a (1:ℂ) one_ne_zero
    filter_upwards [T.eventually iso,self_mem_nhdsWithin] with t e ht
    simp only [one_mul] at e
    rw [←Complex.ofReal_add]
    exact C.response_real_on_free_axis B (by linarith [show 0<t from ht]) (by simpa only [Complex.ofReal_add] using e)
  exact determinant_root_quotient_alternative A N (nonzero_germ_of_isolated iso)
    (nonzero_germ_of_isolated (C.numerator_zeros_isolated B (a:ℂ) h)) root S R

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_visible_pole_classification

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
