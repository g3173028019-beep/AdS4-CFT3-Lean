import AdS4CFT3.DiskQESCovariantIntegratedTwoNormalVariation
import AdS4CFT3.DiskQESCovariantWeakTemporalPhysicalCutoff

/-! # Actual physical spatial graph and weak temporal gradient variation

A compact C² periodic spatial chart test gives a literal
physical spatial graph line, preserving its original cubic
UV class. A compact temporal chart test is an actual member
of the completed periodic gradient space, and adding its
scaled gradient is legitimate. All five varied measured jets
and the actual determinant agree a.e. with the finite regular
chart line. Outside the compact test support both graphs'
measured geometry is exactly unchanged.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def physicalCovariantSpatialLine (h : ℝ→ℝ→ℝ) (ψ : ℝ×ℝ→ℝ) (s : ℝ):ℝ→ℝ→ℝ:=
  sumPhysicalGraph h (scalePhysicalGraph s (compactChartGraph ψ))

theorem actual_covariant_spatial_line_physical {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a b : ℝ} (A : 0<a) (B : b<1) (Z : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (s : ℝ):
    PhysicalFiniteGraph (physicalCovariantSpatialLine h ψ s):=
  physical_graph_add H (physical_graph_scale s (compact_chart_trial_physical C P A B Z))

theorem actual_covariant_spatial_line_periodic {h : ℝ→ℝ→ℝ} (H : CirclePeriodicGraph h)
    {ψ : ℝ×ℝ→ℝ} (P : CirclePeriodicGraph (compactChartGraph ψ)) (s : ℝ):
    CirclePeriodicGraph (physicalCovariantSpatialLine h ψ s) := by
  intro t φ
  unfold physicalCovariantSpatialLine sumPhysicalGraph scalePhysicalGraph
  rw [H t φ,P t φ]

theorem actual_covariant_spatial_line_derivatives {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (s : ℝ):
    measuredGraphR (physicalCovariantSpatialLine h ψ s)=ᵐ[diskMeasure]
      (fun x=>measuredGraphR h x+s*compactChartPartialR ψ x) ∧
    measuredGraphA (physicalCovariantSpatialLine h ψ s)=ᵐ[diskMeasure]
      fun x=>measuredGraphA h x+s*compactChartPartialA ψ x := by
  let G:=compact_chart_graph_jets C
  constructor
  · filter_upwards [ae_actual_depth] with x T
    unfold measuredGraphR physicalCovariantSpatialLine
    rw [graph_radial_add H.jets (graph_jets_scale s G) T,graph_radial_scale s G T,compact_chart_radial_eq C]
  · filter_upwards [ae_actual_depth] with x T
    unfold measuredGraphA physicalCovariantSpatialLine
    rw [graph_angular_add H.jets (graph_jets_scale s G) T,graph_angular_scale s G T,compact_chart_angular_eq C]

def physicalCovariantTemporalLine (u : DiskEnergyHilbert) {χ : ℝ×ℝ→ℝ}
    (G : PhysicalFiniteGraph (compactChartGraph χ)) (s : ℝ):DiskEnergyHilbert:=u+s • diskEnergyVector G

theorem actual_covariant_temporal_line_derivatives (u : DiskEnergyHilbert) {χ : ℝ×ℝ→ℝ}
    (G : PhysicalFiniteGraph (compactChartGraph χ)) (C : ContDiff ℝ 2 χ) (s : ℝ):
    weakUnweightedR (physicalCovariantTemporalLine u G s)=ᵐ[diskMeasure]
      (fun x=>weakUnweightedR u x+s*compactChartPartialR χ x) ∧
    weakUnweightedA (physicalCovariantTemporalLine u G s)=ᵐ[diskMeasure]
      fun x=>weakUnweightedA u x+s*compactChartPartialA χ x := by
  obtain ⟨R0,A0⟩:=actual_weak_temporal_graph_derivatives G
  obtain ⟨R1,A1⟩:=weak_temporal_unweighted_scale s (diskEnergyVector G)
  obtain ⟨R2,A2⟩:=weak_temporal_unweighted_add u (s • diskEnergyVector G)
  constructor
  · filter_upwards [R0,R1,R2] with x X Y Z
    change weakUnweightedR (u+s • diskEnergyVector G) x=_
    rw [Z,Y,X]
    unfold measuredGraphR
    rw [compact_chart_radial_eq C]
  · filter_upwards [A0,A1,A2] with x X Y Z
    change weakUnweightedA (u+s • diskEnergyVector G) x=_
    rw [Z,Y,X]
    unfold measuredGraphA
    rw [compact_chart_angular_eq C]

theorem actual_covariant_physical_line_det_exact {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    (G : PhysicalFiniteGraph (compactChartGraph χ)) (s : ℝ):
    weakTemporalDeterminant (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)=ᵐ[diskMeasure]
      fun x=>covariantChartLineDeterminant H P Q R A ψ χ (s,x) := by
  obtain ⟨P0,Q0⟩:=actual_covariant_spatial_line_derivatives H0 Cψ s
  obtain ⟨R0,A0⟩:=actual_covariant_temporal_line_derivatives u G Cχ s
  filter_upwards [P0,Q0,R0,A0,M.heightRep,M.spatialRadialRep,M.spatialAngularRep,M.temporalRadialRep,M.temporalAngularRep]
    with x P1 Q1 R1 A1 H1 P2 Q2 R2 A2
  unfold weakTemporalDeterminant covariantChartLineDeterminant covariantVariedChart
  rw [P1,Q1,R1,A1,P2,Q2,R2,A2]
  change determinant x.1 (measuredGraphHeight h x+s*ψ x) _ _ _ _=_
  rw [H1]

theorem actual_covariant_physical_line_area_exact {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    (G : PhysicalFiniteGraph (compactChartGraph χ)) (s : ℝ):
    weakTemporalCovariantAreaDensity (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s)=ᵐ[diskMeasure]
      fun x=>covariantChartLineArea H P Q R A ψ χ (s,x) := by
  filter_upwards [actual_covariant_physical_line_det_exact H0 M Cψ Cχ G s] with x X
  unfold weakTemporalCovariantAreaDensity
  rw [X]
  rfl

theorem actual_covariant_chart_line_outside_support {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    {a b : ℝ} (Zψ : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ : ∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0)
    {x : ℝ×ℝ} (X : x.1∉Icc a b) (H P Q R A : ℝ×ℝ→ℝ) (s : ℝ):
    covariantChartLineDeterminant H P Q R A ψ χ (s,x)=regularTemporalDeterminant H P Q R A x ∧
      covariantChartLineArea H P Q R A ψ χ (s,x)=covariantChartLineArea H P Q R A ψ χ (0,x) := by
  obtain ⟨ψR,ψA⟩:=compact_chart_derivatives_outside Zψ (φ:=x.2) X
  obtain ⟨χR,χA⟩:=compact_chart_derivatives_outside Zχ (φ:=x.2) X
  rw [compact_chart_radial_eq Cψ] at ψR
  rw [compact_chart_angular_eq Cψ] at ψA
  rw [compact_chart_radial_eq Cχ] at χR
  rw [compact_chart_angular_eq Cχ] at χA
  unfold covariantChartLineDeterminant covariantChartLineArea covariantVariedChart regularTemporalDeterminant
  simp only [Zψ x X,ψR,ψA,χR,χA,mul_zero,zero_mul,add_zero,and_self]

theorem actual_covariant_physical_line_feasible {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {ψ χ : ℝ×ℝ→ℝ} (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ)
    (G : PhysicalFiniteGraph (compactChartGraph χ))
    {a b δ : ℝ} (Zψ : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (Zχ : ∀x:ℝ×ℝ,x.1∉Icc a b→χ x=0)
    (D : ∀s∈Icc (-δ) δ,∀x∈Icc a b×ˢIcc (0:ℝ) (2*π),0<covariantChartLineDeterminant H P Q R A ψ χ (s,x))
    {s : ℝ} (S : s∈Icc (-δ) δ):
    ∀ᵐx ∂diskMeasure,0<weakTemporalDeterminant (physicalCovariantSpatialLine h ψ s) (physicalCovariantTemporalLine u G s) x := by
  filter_upwards [actual_covariant_physical_line_det_exact H0 M Cψ Cχ G s,ae_actual_depth,ae_actual_angular_chart] with x E T Q0
  rw [E]
  by_cases X:x.1∈Icc a b
  · exact D s S x ⟨X,Ioc_subset_Icc_self Q0⟩
  · rw [(actual_covariant_chart_line_outside_support Cψ Cχ Zψ Zχ X H P Q R A s).1]
    exact M.strictInterior x T

#print axioms actual_covariant_physical_line_feasible
#print axioms actual_covariant_physical_line_area_exact
end AdS4CFT3.DiskQES.Covariant
