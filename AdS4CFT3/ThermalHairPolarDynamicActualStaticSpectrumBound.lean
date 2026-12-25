import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource
import AdS4CFT3.ThermalHairPolarDynamicStaticSourceExtension

/-!
# Exact compact polar determinant static-extension criterion

The zero frequency is not obtained by setting z=0 in
a divided dynamical reconstruction. Instead any local
holomorphic extension of the *source determinant* which
agrees on the positive growing-half-plane neighborhood
would exclude all accumulation at zero. The actual
nonzero-frequency imaginary flux and real growth bound
supply the other hypotheses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem dirichlet_finite_with_true_static_extension (B:WeylBackground P)
    {e:ℂ→ℂ} (E:AnalyticAt ℂ e 0)
    (agree:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.dirichletDet z=e z):
    {r:ℝ|0<r∧C.dirichletDet (r:ℂ)=0}.Finite:=by
  obtain ⟨K,K0,cut⟩:=B.dirichlet_real_growth_cutoff
  exact all_real_growth_finite_with_local_static_extension K0 E
    (fun z zr zi=>C.dirichlet_nonzero_offaxis B zr zi) agree
    (C.dirichlet_zeros_isolated B)
    (fun r rp h=>(C.dirichlet_free_iff B rp).mp (cut r rp h))

theorem robin_finite_with_true_static_extension (B:WeylBackground P) (κ:ℝ)
    {e:ℂ→ℂ} (E:AnalyticAt ℂ e 0)
    (agree:∀ᶠ z:ℂ in 𝓝 0,0<z.re→C.robinDet κ z=e z)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    {r:ℝ|0<r∧RealRobinMode P κ (r:ℂ)}.Finite:=by
  obtain ⟨K,K0,cut⟩:=B.robin_real_growth_cutoff κ bgQ
  have F:=all_real_growth_finite_with_local_static_extension K0 E
    (fun z zr zi=>C.robin_nonzero_offaxis B zr zi κ) agree
    (C.robin_zeros_isolated B κ)
    (fun r rp h D=>cut r rp h ((C.robin_mode_iff B rp κ).mpr D))
  apply F.subset
  intro r hr
  exact ⟨hr.1,(C.robin_mode_iff B hr.1 κ).mp hr.2⟩

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.robin_finite_with_true_static_extension
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
