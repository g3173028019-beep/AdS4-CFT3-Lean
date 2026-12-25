import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStressMatrixBridge
/-!
# Actual EF density matrices for the generic stress lowering

The six verified Hodge slots are not a new tensor
convention. Their antisymmetric entries equal the true
matrix products of the barred inverse, lower field,
inverse variation and volume variation. Combined with
the metric inverse identity, the general matrix stress
lowering theorem applies directly to all physical
covariant Einstein stress rows without dense expansion.
-/
noncomputable section
set_option maxHeartbeats 450000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.EFCovariant

lemma actual_raise_matrix (f:ℂ) (P:Two):
    entry (raise f 0 0 P)=matrixFieldDensity (barredEFInverse f) (entry P):=by
  funext i j
  rw [Hodge_coeffs]
  fin_cases i <;>fin_cases j <;>simp [matrixFieldDensity,mm,barredEFInverse,entry,Fin.sum_univ_four] <;>ring

lemma actual_metric_charge_matrix (f q b:ℂ) (h:EFMetricTangent):
    entry (densityMetricTwo f h (chargeTwo q b))=
      tensorPlus (tensorPlus
        (mm (mm (tangentInverse f h) (entry (chargeTwo q b))) (barredEFInverse f))
        (mm (mm (barredEFInverse f) (entry (chargeTwo q b))) (tangentInverse f h)))
        (tensorScale (tangentVolume f h) (matrixFieldDensity (barredEFInverse f) (entry (chargeTwo q b)))):=by
  funext i j
  rw [actual_charge_density_metric]
  fin_cases i <;>fin_cases j <;>
    simp [tensorPlus,tensorScale,matrixFieldDensity,mm,barredEFInverse,chargeTwo,entry,entry_lin,lin,Fin.sum_univ_four]
  all_goals
    simp [tangent_inverse_exact,tangentInverseComponents,EFMetricTangent.entry,tangent_volume_exact,
      electricMetricDensity,magneticMetricDensity,chargeMetricFactor] <;>ring

lemma actual_field_tangent_matrix (f q b:ℂ) (h:EFMetricTangent) (F:Two):
    entry (actualFieldTangentPair f q b h F).J=
      matrixFieldDensityVar (barredEFInverse f) (tangentInverse f h)
        (entry (chargeTwo q b)) (entry F) (tangentVolume f h):=by
  funext i j
  unfold actualFieldTangentPair actualDensityTangent
  rw [entry_lin,actual_raise_matrix,actual_metric_charge_matrix]
  unfold matrixFieldDensityVar tensorPlus tensorScale matrixFieldDensity
  ring

lemma actual_barred_metric_inverse (f:ℂ):
    mm (actualBarredStressJet f).g (actualBarredStressJet f).W=tensorOne:=by
  funext i j
  fin_cases i <;>fin_cases j <;>
    simp [actualBarredStressJet,barredMetricCovar,down,AdS4CFT3.Planar.Mix.sym,barredEFInverse,mm,
      tensorOne,Fin.sum_univ_four]

theorem actual_covariant_density_bridge_matrix (f q b:ℂ) (h:EFMetricTangent) (F:Two) (i j:Fin 4):
    actualCovariantDensityBridge f q b h F i j:=by
  let G:=actualBarredStressJet f
  let H:=actualBarredTangentJet h
  let P:=actualBackgroundPair f q b
  let D:=actualFieldTangentPair f q b h F
  have J:entry P.J=matrixFieldDensity G.W (entry P.F):=actual_raise_matrix f (chargeTwo q b)
  have JD:entry D.J=matrixFieldDensityVar G.W (inverseVar G H) (entry P.F) (entry D.F) (tangentVolume f h):=
    actual_field_tangent_matrix f q b h F
  exact (matrix_density_to_covariant H (actual_barred_metric_inverse f) P D (tangentVolume f h) J JD i j).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
