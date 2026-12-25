import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantRicciSymmetry
/-!
# Actual symmetric metric jets in the EF chart

The tensor slots of the actual metric first and second
coordinate derivatives are symmetric, including the radial
conformal factors and the mixed Fourier coordinate partials.
Only the traced connection derivative enters the antisymmetric
Ricci variation.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

lemma ef_bar_sym (b:Background) (i j:I):barEF b i j=barEF b j i:=by
  fin_cases i <;>fin_cases j <;>simp [barEF]
lemma ef_barD_sym (b:Background) (i j:I):barEFD b i j=barEFD b j i:=by
  fin_cases i <;>fin_cases j <;>simp [barEFD]
lemma ef_barDD_sym (b:Background) (i j:I):barEFDD b i j=barEFDD b j i:=by
  fin_cases i <;>fin_cases j <;>simp [barEFDD]
lemma ef_pert_sym (e:EFComponents) (i j:I):efMetricPert e i j=efMetricPert e j i:=by
  fin_cases i <;>fin_cases j <;>simp [efMetricPert,invariantMetricMatrix]

lemma ef_metric_lower_sym (b:Background):LowerSym (efPhysicalMetricJet b).d:=by
  intro a i j
  simp only [efPhysicalMetricJet,ef_barD_sym b i j,ef_bar_sym b i j]
lemma ef_metric_lowerD_sym (b:Background):LowerDSym (efPhysicalMetricJet b).dd:=by
  intro a c i j
  simp only [efPhysicalMetricJet,ef_barDD_sym b i j,ef_barD_sym b i j,ef_bar_sym b i j]

lemma ef_variation_lower_sym (x s k:ℂ) (e d dd:EFComponents):
    LowerSym (efPhysicalVariationJet x s k e d dd).d:=by
  intro a i j
  simp only [efPhysicalVariationJet,efUnscaledHD,efUnscaledH,ef_pert_sym e i j,ef_pert_sym d i j]

lemma ef_variation_lowerD_sym (x s k:ℂ) (e d dd:EFComponents):
    LowerDSym (efPhysicalVariationJet x s k e d dd).dd:=by
  intro a c i j
  simp only [efPhysicalVariationJet,efUnscaledHDD,efUnscaledHD,efUnscaledH,
    ef_pert_sym e i j,ef_pert_sym d i j,ef_pert_sym dd i j]

theorem ef_ricci_antisymmetric_trace (b:Background) (s k:ℂ) (e d dd:EFComponents) (i j:I):
    let g:=efPhysicalMetricJet b
    let h:=efPhysicalVariationJet b.x s k e d dd
    RicVar g h i j-RicVar g h j i=
      ∑l:I,(gammaVarD g h i l j l-gammaVarD g h j l i l):=
  RicVar_antisymmetric_trace (ef_metric_lower_sym b) (ef_metric_lowerD_sym b)
    (ef_variation_lower_sym b.x s k e d dd) (ef_variation_lowerD_sym b.x s k e d dd) i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
