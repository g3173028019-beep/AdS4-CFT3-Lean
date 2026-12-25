import AdS4CFT3.DiskQESCovariantPhysicalCutLineIntegral

/-! # Actual regulated two-normal area derivative and finite relative difference

For a genuine compact physical two-normal line the exact
regulated area difference agrees with the changed chart collar
for all sufficiently small true physical-z regulators.
The actual covariant variation derivative is therefore
independent of such regulators and equals the explicit
two-normal first variation integral. This is a genuine
finite relative-area statement; no renormalization of
unrelated surfaces or unjustified UV exchange of limits.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

set_option maxHeartbeats 600000 in
theorem actual_covariant_physical_compact_normal_variation {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u : DiskEnergyHilbert} (U : u∈weakTemporalSpacelikeDomain h)
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {a b : ℝ} (A0 : 0<a) (B0 : b<1)
    (Pψ : CirclePeriodicGraph (compactChartGraph ψ)) (Pχ : CirclePeriodicGraph (compactChartGraph χ))
    (Zψ : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ : ∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0):
    let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
    let G:=compact_chart_trial_physical Cχ Pχ A0 B0 Zχ
    ∃δ>0,∃p0>0,
      (∀s∈Icc (-δ) δ,∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x) ∧
      (∀s∈Icc (-δ) δ,∀p∈Ioo (0:ℝ) p0,
        weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)-
          weakTemporalCovariantCutArea p h u=
          (∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)-
          (∫x in K,covariantChartLineArea H P Q R A ψ χ (0,x) ∂diskMeasure)) ∧
      (∀p∈Ioo (0:ℝ) p0,HasDerivAt (fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s)
        (physicalCovariantTemporalLine u G s)-weakTemporalCovariantCutArea p h u)
        (∫x in K,actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure) 0) := by
  dsimp only
  let G:=compact_chart_trial_physical Cχ Pχ A0 B0 Zχ
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  have J:∃δ>0,(∀s∈Icc (-δ) δ,∀x∈K,0<covariantChartLineDeterminant H P Q R A ψ χ (s,x)) ∧
      HasDerivAt (fun s=>∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)
        (∫x in K,actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure) 0:=
    actual_covariant_compact_two_normal_variation M Cψ Cχ (a:=a) (b:=b) A0 B0
  obtain ⟨δ,δ0,D,V⟩:=J
  obtain ⟨p0,p0pos,E⟩:=covariant_uniform_compact_collar_retained M.heightSmooth.continuous Cψ.continuous M.heightRep A0 δ0 (b:=b)
  have Aeq (s:ℝ) (T:s∈Icc (-δ) δ) (p:ℝ) (P0:p∈Ioo 0 p0):weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)-
      weakTemporalCovariantCutArea p h u=(∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)-
      (∫x in K,covariantChartLineArea H P Q R A ψ χ (0,x) ∂diskMeasure):=
    actual_covariant_compact_cut_line_integral_difference S U M Cψ Cχ G (a:=a) (b:=b) (p:=p) (s:=s) A0 B0 P0.1 Zψ Zχ (E s T p P0)
  have D0:∀s∈Icc (-δ) δ,∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x:=
    fun s T=>actual_covariant_physical_line_feasible S.shape M Cψ Cχ G (a:=a) (b:=b) (δ:=δ) Zψ Zχ D (s:=s) T
  have V2:∀p∈Ioo (0:ℝ) p0,HasDerivAt (fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s)
        (physicalCovariantTemporalLine u G s)-weakTemporalCovariantCutArea p h u)
        (∫x in K,actualChartNormalVariation H P Q R A ψ χ x ∂diskMeasure) 0:=by
    intro p P0
    have V0:=V.sub_const (∫x in K,covariantChartLineArea H P Q R A ψ χ (0,x) ∂diskMeasure)
    have EE:(fun s=>weakTemporalCovariantCutArea p (physicalCovariantSpatialLine h ψ s)
        (physicalCovariantTemporalLine u G s)-weakTemporalCovariantCutArea p h u)=ᶠ[𝓝 (0:ℝ)]
      (fun s=>(∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure)-
        (∫x in K,covariantChartLineArea H P Q R A ψ χ (0,x) ∂diskMeasure)):=by
      filter_upwards [Icc_mem_nhds (neg_neg_of_pos δ0) δ0] with s T
      exact Aeq s T p P0
    exact V0.congr_of_eventuallyEq EE
  exact ⟨δ,δ0,p0,p0pos,D0,Aeq,V2⟩

#print axioms actual_covariant_physical_compact_normal_variation
end AdS4CFT3.DiskQES.Covariant
