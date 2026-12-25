import AdS4CFT3.DiskQESCovariantCompactTwoNormalLine

/-! # Exact simultaneous integrated covariant normal derivative on a collar

The true two-normal finite area has a positive causal determinant
for one parameter strip on the entire compact physical collar.
Its actual integral is differentiable at zero, and the derivative
is the spatial height force plus the two spatial momentum-gradient
pairings minus the two positive temporal loss momentum pairings.
This is the explicit mixed-minor Lorentzian shape derivative
used for local covariant saddle conditions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def regularSpatialMomentumR (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  spatialConjugateMomentumR x.1 (H x) (P x) (Q x) (R x) (A x)/x.1^2

def regularSpatialMomentumA (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  spatialConjugateMomentumA x.1 (H x) (P x) (Q x) (R x) (A x)/x.1^2

def regularSpatialHeightForce (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  explicitSpatialHeightForce x.1 (H x) (P x) (Q x) (R x) (A x)/x.1^2

def actualChartNormalVariation (H P Q R A ψ χ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  regularSpatialHeightForce H P Q R A x*ψ x+
  regularSpatialMomentumR H P Q R A x*compactChartPartialR ψ x+
  regularSpatialMomentumA H P Q R A x*compactChartPartialA ψ x-
  regularTemporalMomentumR H P Q R A x*compactChartPartialR χ x-
  regularTemporalMomentumA H P Q R A x*compactChartPartialA χ x

theorem covariant_chart_line_zero_variation (H P Q R A ψ χ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):
    covariantChartLineDerivative H P Q R A ψ χ (0,x)=actualChartNormalVariation H P Q R A ψ χ x := by
  unfold covariantChartLineDerivative covariantVariedChart covariantNormalFirstVariationDensity actualChartNormalVariation
    regularSpatialHeightForce regularSpatialMomentumR regularSpatialMomentumA regularTemporalMomentumR regularTemporalMomentumA regularTemporalDeterminant
  simp only [zero_mul,add_zero]
  ring

theorem actual_covariant_compact_two_normal_variation {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ) {a b : ℝ} (A0 : 0<a) (B0 : b<1):
    let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
    ∃δ>0,(∀s∈Icc (-δ) δ,∀x∈S,0<covariantChartLineDeterminant H P Q R A ψ χ (s,x)) ∧
      HasDerivAt (fun s=>∫x in S,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)
        (∫x in S,actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure) 0 := by
  dsimp only
  let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
  let O:={z:ℝ×(ℝ×ℝ)|z.2.1∈Ioo (0:ℝ) 1}
  have HS:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  have HO:IsOpen O:=isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  have T:∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A0.trans_le X.1.1,X.1.2.trans_lt B0⟩
  have CD:∀z∈O,ContinuousAt (covariantChartLineDeterminant H P Q R A ψ χ) z:=
    fun z Z=>covariant_chart_line_det_continuousAt M.heightSmooth.continuous M.spatialRadialSmooth.continuous
      M.spatialAngularSmooth.continuous M.temporalRadialSmooth.continuous M.temporalAngularSmooth.continuous Cψ Cχ Z
  have D0:∀x∈S,(0,x)∈O ∧ 0<covariantChartLineDeterminant H P Q R A ψ χ (0,x):=by
    intro x X
    exact ⟨T x X,by rw [covariant_chart_line_zero_det];exact M.strictInterior x (T x X)⟩
  obtain ⟨δ,δ0,D⟩:=covariant_compact_positive_parameter_strip HS HO CD D0
  refine ⟨δ,δ0,fun s S0 x X=>(D s S0 x X).2,?_⟩
  let f:=fun s x=>covariantChartLineArea H P Q R A ψ χ (s,x)
  let g:=fun s x=>covariantChartLineDerivative H P Q R A ψ χ (s,x)
  have F:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>f z.1 z.2) (Icc (-δ) δ×ˢS):=
    fun z Z=>(covariant_chart_line_area_continuousAt M.heightSmooth.continuous M.spatialRadialSmooth.continuous
      M.spatialAngularSmooth.continuous M.temporalRadialSmooth.continuous M.temporalAngularSmooth.continuous Cψ Cχ (T _ Z.2)).continuousWithinAt
  have G:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>g z.1 z.2) (Icc (-δ) δ×ˢS):=
    fun z Z=>(covariant_chart_line_derivative_continuousAt M.heightSmooth.continuous M.spatialRadialSmooth.continuous
      M.spatialAngularSmooth.continuous M.temporalRadialSmooth.continuous M.temporalAngularSmooth.continuous Cψ Cχ (T _ Z.2)
      (D _ Z.1 _ Z.2).2).continuousWithinAt
  have J:∀s∈Icc (-δ) δ,∀x∈S,HasDerivAt (fun l=>f l x) (g s x) s:=by
    intro s S0 x X
    exact covariant_normal_area_line_variation_at (T x X) (H x) (P x) (Q x) (R x) (A x)
      (ψ x) (compactChartPartialR ψ x) (compactChartPartialA ψ x)
      (compactChartPartialR χ x) (compactChartPartialA χ x) s (D s S0 x X).2
  have E:=covariant_compact_integrated_parameter_derivative HS δ0 F G J
  have R0:(∫x in S,g 0 x ∂diskMeasure)=(∫x in S,actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure):=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>covariant_chart_line_zero_variation H P Q R A ψ χ x
  rw [R0] at E
  exact E

#print axioms actual_covariant_compact_two_normal_variation
end AdS4CFT3.DiskQES.Covariant
