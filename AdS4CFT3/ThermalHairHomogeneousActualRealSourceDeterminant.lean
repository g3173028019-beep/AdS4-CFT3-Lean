import AdS4CFT3.ThermalHairHomogeneousActualStaticStateHessian

/-! # Real physical source determinant is exactly the genuine complex canonical determinant

The actual regular static scalar and thermal columns have proved
reality, so their real response determinant is not a separately
assumed matrix. Its complex lift equals the actual canonical
temperature/Robin source determinant. This transports nondegeneracy
to the real thermodynamic Legendre chart without an additional
reality or rank condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

theorem complex_ofReal_re_of_im_zero {z:ℂ} (h:z.im=0):(z.re:ℂ)=z:=by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using h.symm

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)

theorem actual_real_source_det
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ):
    let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    (H.det:ℂ)=C.det:=by
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  obtain ⟨ta,tJ,ja,jJ,_,_⟩:=M.actual_real_thermal_columns A B T κ
  change ((C.tA.re*C.jJ.re-C.tJ.re*C.jA.re:ℝ):ℂ)=C.det
  unfold ThermalSourceMatrix.det
  push_cast
  rw [complex_ofReal_re_of_im_zero ta,complex_ofReal_re_of_im_zero jJ,
    complex_ofReal_re_of_im_zero tJ,complex_ofReal_re_of_im_zero ja]

theorem actual_real_source_det_nonzero_iff
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ):
    (M.realStateResponse A.k d₀ l p₀ κ vol G).det≠0↔
      (M.thermalSourceMatrix A.k d₀ l p₀ κ).det≠0:=by
  rw [←M.actual_real_source_det A B T κ vol G,Complex.ofReal_ne_zero]

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_real_source_det_nonzero_iff
end AdS4CFT3.Scalar.Thermal.Homogeneous
