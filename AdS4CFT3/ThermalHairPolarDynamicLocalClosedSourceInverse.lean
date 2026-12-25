import AdS4CFT3.ThermalHairPolarDynamicClosedAdvancedTracePair
import AdS4CFT3.ThermalHairPolarDynamicFullPhysicalRobinReadouts

/-!
# Local analytic physical source inverse through closed half-plane centers

The two locally normalized regular advanced columns give analytic
metric, BF source, BF value, shear and current readouts. The two
source rows are either m and alpha or m and kappa alpha minus beta.
A single inverse formula applies in either quantization, including a
nonzero point on the imaginary Laplace axis provided its physical
determinant is nonzero. The actual axis absorption theorem supplies
this latter condition, rather than postulating it as a retarded input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace LocalFullRegularAdvancedFamily
variable {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z₀:ℂ} (L:LocalFullRegularAdvancedFamily P τ z₀)

def localRobinRow (κ:ℝ) (i:Fin 2) (z:ℂ):ℂ:=(κ:ℂ)*L.α i z-L.β i z

def localSourceDet (row:Fin 2→ℂ→ℂ) (z:ℂ):ℂ:=
  L.m 0 z*row 1 z-L.m 1 z*row 0 z

def localFirst (row:Fin 2→ℂ→ℂ) (m j z:ℂ):ℂ:=
  (m*row 1 z-L.m 1 z*j)/L.localSourceDet row z

def localSecond (row:Fin 2→ℂ→ℂ) (m j z:ℂ):ℂ:=
  (L.m 0 z*j-row 0 z*m)/L.localSourceDet row z

def localDriven (row v:Fin 2→ℂ→ℂ) (m j z:ℂ):ℂ:=
  L.localFirst row m j z*v 0 z+L.localSecond row m j z*v 1 z

theorem local_robin_row_analytic (κ:ℝ) (i:Fin 2):
    AnalyticAt ℂ (L.localRobinRow κ i) z₀:=
  (analyticAt_const.mul (L.αAnalytic i)).sub (L.βAnalytic i)

theorem local_source_det_analytic (row:Fin 2→ℂ→ℂ) (A:∀i,AnalyticAt ℂ (row i) z₀):
    AnalyticAt ℂ (L.localSourceDet row) z₀:=
  ((L.mAnalytic 0).mul (A 1)).sub ((L.mAnalytic 1).mul (A 0))

theorem local_source_nonzero_near (row:Fin 2→ℂ→ℂ) (A:∀i,AnalyticAt ℂ (row i) z₀)
    (D:L.localSourceDet row z₀≠0):
    ∀ᶠ z in 𝓝 z₀,L.localSourceDet row z≠0:=
  (L.local_source_det_analytic row A).continuousAt.eventually_ne D

theorem local_first_analytic (row:Fin 2→ℂ→ℂ) (A:∀i,AnalyticAt ℂ (row i) z₀)
    (D:L.localSourceDet row z₀≠0) (m j:ℂ):
    AnalyticAt ℂ (L.localFirst row m j) z₀:=
  ((analyticAt_const.mul (A 1)).sub ((L.mAnalytic 1).mul analyticAt_const)).div
    (L.local_source_det_analytic row A) D

theorem local_second_analytic (row:Fin 2→ℂ→ℂ) (A:∀i,AnalyticAt ℂ (row i) z₀)
    (D:L.localSourceDet row z₀≠0) (m j:ℂ):
    AnalyticAt ℂ (L.localSecond row m j) z₀:=
  (((L.mAnalytic 0).mul analyticAt_const).sub ((A 0).mul analyticAt_const)).div
    (L.local_source_det_analytic row A) D

theorem local_driven_analytic (row v:Fin 2→ℂ→ℂ)
    (A:∀i,AnalyticAt ℂ (row i) z₀) (V:∀i,AnalyticAt ℂ (v i) z₀)
    (D:L.localSourceDet row z₀≠0) (m j:ℂ):
    AnalyticAt ℂ (L.localDriven row v m j) z₀:=
  ((L.local_first_analytic row A D m j).mul (V 0)).add
    ((L.local_second_analytic row A D m j).mul (V 1))

theorem local_drive_exact_sources (row:Fin 2→ℂ→ℂ) (m j:ℂ) {z:ℂ}
    (D:L.localSourceDet row z≠0):
    L.localDriven row L.m m j z=m∧L.localDriven row row m j z=j:=
  cramer_two_rows D

theorem local_robin_drive_exact (κ:ℝ) (m j:ℂ) {z:ℂ}
    (D:L.localSourceDet (L.localRobinRow κ) z≠0):
    L.localDriven (L.localRobinRow κ) L.m m j z=m ∧
      (κ:ℂ)*L.localDriven (L.localRobinRow κ) L.α m j z-
        L.localDriven (L.localRobinRow κ) L.β m j z=j:=by
  have E:=L.local_drive_exact_sources (L.localRobinRow κ) m j D
  refine ⟨E.1,?_⟩
  unfold localDriven localRobinRow at E ⊢
  linear_combination E.2

end LocalFullRegularAdvancedFamily
#print axioms LocalFullRegularAdvancedFamily.local_driven_analytic
#print axioms LocalFullRegularAdvancedFamily.local_robin_drive_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
