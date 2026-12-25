import AdS4CFT3.ThermalHairHomogeneousActualSpectralResponse
import AdS4CFT3.ThermalHairPolarDynamicFiniteGrowthSpectrum

/-! Actual source-root finite spectrum reduction to a compact real interval and isolated physical analytic roots. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousDirichletGrowth (α:ℂ→ℂ):Set ℂ:={z∈openLaplace | α z=0}
def homogeneousRobinGrowth (κ:ℝ) (α β:ℂ→ℂ):Set ℂ:={z∈openLaplace | actualRobinSource κ α β z=0}

theorem actual_real_positive_growth_set_finite
    {f:ℂ→ℂ} {e b:ℝ} (ep:0<e) (bp:0<b)
    (ana:∀z∈openLaplace,AnalyticAt ℂ f z)
    (witness:f (1+Complex.I)≠0)
    (range:∀z∈openLaplace,f z=0→z.im=0∧e≤z.re∧z.re<b):
    {z∈openLaplace|f z=0}.Finite:=by
  have A:AnalyticOnNhd ℂ f {z:ℂ|0<z.re}:=ana
  have iso:=growth_halfplane_isolated A (show 0<(1+Complex.I).re by simp) witness
  let K:Set ℂ:=Complex.ofReal '' Icc e b
  have Kc:IsCompact K:=isCompact_Icc.image Complex.continuous_ofReal
  have Kp:∀z∈K,0<z.re:=by
    rintro z ⟨r,hr,rfl⟩
    exact ep.trans_le hr.1
  have fin:=compact_isolated_source_zeros_finite Kc (fun z hz=>iso z (Kp z hz))
  apply fin.subset
  intro z hz
  obtain ⟨im,lo,hi⟩:=range z hz.1 hz.2
  have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [im]
  exact ⟨⟨z.re,⟨lo,hi.le⟩,eq⟩,hz.2⟩

#print axioms actual_real_positive_growth_set_finite
end AdS4CFT3.Scalar.Thermal.Homogeneous
