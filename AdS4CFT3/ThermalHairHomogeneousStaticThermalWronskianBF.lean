import AdS4CFT3.ThermalHairHomogeneousStaticCrossWronskian
import AdS4CFT3.ThermalHairHomogeneousAdvancedBilinearWronskian

/-!
# Complex bilinear sourced thermal Wronskian BF endpoint

Unlike the flux using complex conjugation, the
thermodynamic reciprocity Wronskian is bilinear.
Its UV value is exactly β_h α_q−α_h β_q. The two
strong logarithmic normal estimates are essential:
the subtraction by L N cancels the divergent terms
before the endpoint limit. This lemma applies to
the physically constructed independent static
columns and does not assume either source nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_bilinear_cross_Wronskian_BF_identity
    {r:ℝ} (rp:0<r) {s:ℝ→ℝ} (sn:s r≠0) (ψ η φ χ:ℝ→ℂ):
    homogeneousBilinearWronskian ψ η φ χ r=((s r/r^2:ℝ):ℂ)*
      (homogeneousBFValue ψ r*homogeneousBFNormal s φ χ r-
        homogeneousBFNormal s ψ η r*homogeneousBFValue φ r):=by
  have sq:(Real.sqrt r:ℂ)^2=(r:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt rp.le]
  have E:homogeneousBFValue ψ r*homogeneousBFNormal s φ χ r-
      homogeneousBFNormal s ψ η r*homogeneousBFValue φ r=
      (r:ℂ)*(Real.sqrt r:ℂ)^2/(s r:ℂ)*homogeneousBilinearWronskian ψ η φ χ r:=by
    unfold homogeneousBilinearWronskian homogeneousBFNormal homogeneousBFValue
    ring
  rw [E,sq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr sn] <;> ring

theorem actual_bilinear_cross_Wronskian_BF_limit {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {ψ η φ χ:ℝ→ℂ} {α β A D:ℂ}
    (H:HomogeneousBFTrace P.mu P.s ψ η α β)
    (Q:HomogeneousBFTrace P.mu P.s φ χ A D):
    Tendsto (homogeneousBilinearWronskian ψ η φ χ) atTop (𝓝 (β*A-α*D)):=by
  have Hβ:=physical_BF_log_subtracted_normal_limit H
  have Qβ:=physical_BF_log_subtracted_normal_limit Q
  have Hα:=actual_homogeneous_BF_normal_limit B.mupos H
  have Qα:=actual_homogeneous_BF_normal_limit B.mupos Q
  have m:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have M:=(Complex.continuous_ofReal.continuousAt.tendsto.comp m).mul
    ((Hβ.mul Qα).sub (Hα.mul Qβ))
  simp only [Complex.ofReal_one,one_mul] at M
  apply M.congr'
  filter_upwards [eventually_gt_atTop P.R] with r hr
  rw [homogeneous_bilinear_cross_Wronskian_BF_identity (T.radius.trans hr) (T.speed r hr).ne']
  change ((P.s r/r^2:ℝ):ℂ)*((homogeneousBFValue ψ r-dynBFLog P.mu r*homogeneousBFNormal P.s ψ η r)*
    homogeneousBFNormal P.s φ χ r-homogeneousBFNormal P.s ψ η r*
    (homogeneousBFValue φ r-dynBFLog P.mu r*homogeneousBFNormal P.s φ χ r))=_
  ring

#print axioms actual_bilinear_cross_Wronskian_BF_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
