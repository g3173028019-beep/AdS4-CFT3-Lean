import AdS4CFT3.DiskQESAngularRationalRimCutoff

/-!
# Realized regular inverse slope data and actual exact cutoff derivatives

The regular inverse components of the actual Hilbert
gradient have genuine weak-energy representatives,
classical curl compatibility and periodic chart
conditions. Their rim traces are derived from L².
The anchored primitive has exact physical derivatives
and an actual quadratic rim bound. Multiplication
by the rational cutoff gives exact radial derivative
χR+χ′h and angular derivative χA, retaining separately
differentiable physical graph jets.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure RegularInversePhysicalSlopeModel (u : DiskEnergyHilbert) (R A : ℝ×ℝ→ℝ) : Prop where
  radialSmooth : ContDiff ℝ 1 R
  angularSmooth : ContDiff ℝ 1 A
  radialPeriodic : CirclePeriodicGraph (compactChartGraph R)
  angularPeriodic : CirclePeriodicGraph (compactChartGraph A)
  curl : ∀t∈Icc (0:ℝ) 1,∀φ:ℝ,classicalPhysicalInverseCurl R A (t,φ)=0
  radialRep : weakPhysicalUnweightedRadial u=ᵐ[diskMeasure] R
  angularRep : weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A

theorem regular_inverse_model_primitive_angular {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (anchoredRegularPhysicalPrimitive R t) (A (t,φ)) φ :=
  anchored_regular_primitive_angular S.radialSmooth S.angularSmooth S.curl
    (actual_regular_inverse_angular_rim_zero S.angularSmooth.continuous S.angularPeriodic S.angularRep) T φ

theorem regular_inverse_model_quadratic_rim_bound {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|anchoredRegularPhysicalPrimitive R t φ|≤m*t^2 :=
  actual_regular_primitive_quadratic_rim_bound S.radialSmooth S.radialPeriodic
    (actual_regular_inverse_radial_rim_zero S.radialSmooth.continuous S.radialPeriodic S.radialRep)

def regularInverseRimCutGraph (δ : ℝ) (R : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=
  physicalRationalRimCut δ t*anchoredRegularPhysicalPrimitive R t φ

theorem regular_inverse_rim_cut_has_radial_derivative {R : ℝ×ℝ→ℝ} (C : Continuous R)
    {δ t : ℝ} (D : 0<δ) (T : 0≤t) (φ : ℝ):
    HasDerivAt (fun x=>regularInverseRimCutGraph δ R x φ)
      (physicalRationalRimCutDerivative δ t*anchoredRegularPhysicalPrimitive R t φ+
        physicalRationalRimCut δ t*R (t,φ)) t :=
  (rational_rim_cut_hasDerivAt D T).fun_mul (anchored_regular_primitive_radial C t φ)

theorem regular_inverse_rim_cut_has_angular_derivative {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (δ : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (regularInverseRimCutGraph δ R t) (physicalRationalRimCut δ t*A (t,φ)) φ :=
  (regular_inverse_model_primitive_angular S T φ).const_mul _

theorem regular_inverse_rim_cut_graph_radial {R : ℝ×ℝ→ℝ} (C : Continuous R)
    {δ t : ℝ} (D : 0<δ) (T : 0≤t) (φ : ℝ):
    graphRadial (regularInverseRimCutGraph δ R) t φ=
      physicalRationalRimCutDerivative δ t*anchoredRegularPhysicalPrimitive R t φ+
        physicalRationalRimCut δ t*R (t,φ) :=
  (regular_inverse_rim_cut_has_radial_derivative C D T φ).deriv

theorem regular_inverse_rim_cut_graph_angular {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (δ : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    graphAngular (regularInverseRimCutGraph δ R) t φ=physicalRationalRimCut δ t*A (t,φ) :=
  (regular_inverse_rim_cut_has_angular_derivative S δ T φ).deriv

theorem regular_inverse_rim_cut_periodic {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (δ : ℝ):
    CirclePeriodicGraph (regularInverseRimCutGraph δ R) := by
  intro t φ
  unfold regularInverseRimCutGraph
  rw [anchored_regular_primitive_periodic S.radialPeriodic]

theorem regular_inverse_rim_cut_graph_jets {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    InteriorGraphJets (regularInverseRimCutGraph δ R) := by
  have RC:=S.radialSmooth.continuous
  have Cut:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (physicalRationalRimCut δ) t:=
    fun t T=>(rational_rim_cut_hasDerivAt D T.1.le).differentiableAt
  have Cut1:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (physicalRationalRimCutDerivative δ) t:=by
    intro t T
    unfold physicalRationalRimCutDerivative
    have V:DifferentiableAt ℝ (fun x:ℝ=>(x+δ)^2) t:=(differentiableAt_id.add (differentiableAt_const δ)).pow 2
    exact (differentiableAt_const δ).div V (pow_ne_zero 2 (add_pos T.1 D).ne')
  constructor
  · intro t T φ
    exact (regular_inverse_rim_cut_has_radial_derivative RC D T.1.le φ).differentiableAt
  · intro t T φ
    exact (regular_inverse_rim_cut_has_angular_derivative S δ (Ioo_subset_Icc_self T) φ).differentiableAt
  · intro t T φ
    have R0:= (actual_chart_radial_hasDerivAt S.radialSmooth t φ).differentiableAt
    have H0:= (anchored_regular_primitive_radial RC t φ).differentiableAt
    apply (((Cut1 t T).mul H0).add ((Cut t T).mul R0)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact regular_inverse_rim_cut_graph_radial RC D X.1.le φ
  · intro t T φ
    have A0:=(actual_chart_radial_hasDerivAt S.angularSmooth t φ).differentiableAt
    apply ((Cut t T).mul A0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact regular_inverse_rim_cut_graph_angular S δ (Ioo_subset_Icc_self X) φ
  · intro t T φ
    have R0:=(actual_chart_angular_hasDerivAt S.radialSmooth t φ).differentiableAt
    have H0:=(regular_inverse_model_primitive_angular S (Ioo_subset_Icc_self T) φ).differentiableAt
    apply ((H0.const_mul (physicalRationalRimCutDerivative δ t)).add
      (R0.const_mul (physicalRationalRimCut δ t))).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>regular_inverse_rim_cut_graph_radial RC D T.1.le x
  · intro t T φ
    have A0:=(actual_chart_angular_hasDerivAt S.angularSmooth t φ).differentiableAt
    apply (A0.const_mul (physicalRationalRimCut δ t)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>regular_inverse_rim_cut_graph_angular S δ (Ioo_subset_Icc_self T) x

#print axioms regular_inverse_rim_cut_graph_jets
end AdS4CFT3.DiskQES.Angular
