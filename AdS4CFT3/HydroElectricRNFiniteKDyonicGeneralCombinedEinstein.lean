import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkCombinedEinstein
/-! Extend the genuine combined Einstein and stress Hodge identity from a=3 to arbitrary background charge a, retaining the same u^{-2} EF metric and actual Maxwell physical normalization. -/
noncomputable section
set_option maxHeartbeats 500000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant ExtremalAxial

theorem actual_general_electric_combined_Einstein {s k:ℂ} (B:Background) 
    (p d dd:EFComponents) (t e ee:AxialEFComponents)
    (P:∀i j:Fin 4,efEinsteinResidual B s k p d dd i j=0)
    (T:∀i j:Fin 4,axialOddEinstein B s k t e ee i j=0):
    let G:=efPhysicalMetricJet B
    let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd)
      (axialOddVariation B.x s k t e ee)
    let Q:=combinedPair B.a B.f s k p d t e
    ∀i j:Fin 4,EinsteinVar B.a G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo B.a 0))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j=0:=by
  dsimp only
  have F0:AdS4CFT3.Planar.Dyon.entry (chargeTwo B.a 0)=efFieldBackground B.a:=by
    funext i j
    fin_cases i <;>fin_cases j <;>simp [AdS4CFT3.Planar.Dyon.entry,chargeTwo,efFieldBackground]
  have F1:AdS4CFT3.Planar.Dyon.entry (combinedPair B.a B.f s k p d t e).F=
      tensorPlus (efFieldPert s k p d) (axialOddField s k t e):=by
    funext i j
    exact combined_field_matrix s k p d t e i j
  intro i j
  rw [F0,F1,EinsteinVar_plus]
  change efEinsteinResidual B s k p d dd i j+axialOddEinstein B s k t e ee i j=0
  rw [P i j,T i j,add_zero]

theorem actual_general_combined_rotated_Einstein {s k:ℂ} (B:Background) (x0:B.x≠0)
    (p d dd:EFComponents) (t e ee:AxialEFComponents) (c b:ℂ) (angle:c^2+b^2=1)
    (P:∀i j:Fin 4,efEinsteinResidual B s k p d dd i j=0)
    (T:∀i j:Fin 4,axialOddEinstein B s k t e ee i j=0):
    let G:=efPhysicalMetricJet B
    let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd)
      (axialOddVariation B.x s k t e ee)
    let Q:=rotate c b (combinedPair B.a B.f s k p d t e)
    ∀i j:Fin 4,EinsteinVar B.a G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*B.a) (b*B.a)))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j=0:=by
  let G:=efPhysicalMetricJet B
  let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd) (axialOddVariation B.x s k t e ee)
  let Q:=combinedPair B.a B.f s k p d t e
  let X:=combinedH p t
  change ∀i j:Fin 4,EinsteinVar B.a G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*B.a) (b*B.a)))
      (AdS4CFT3.Planar.Dyon.entry (rotate c b Q).F) i j=0
  intro i j
  have J:Q.J=actualDensityTangent B.f B.a 0 X Q.F:=combined_density_actual B.a B.f s k p d t e
  have qeq:actualFieldTangentPair B.f B.a 0 X Q.F=Q:=by
    unfold actualFieldTangentPair
    rw [←J]
  obtain ⟨g,w⟩:=polar_background_value B
  have h:H.h=(actualPhysicalTangentJet B.x X).h:=physical_combined_variation_value B.x s k p d dd t e ee
  have R:=actual_covariant_stress_duality x0 B.f B.a c b X Q.F angle i j
  rw [qeq] at R
  have eqS:stressVar G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*B.a) (b*B.a)))
      (AdS4CFT3.Planar.Dyon.entry (rotate c b Q).F) i j=
    stressVar G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo B.a 0))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j:=by
    rw [stress_value_jet_congr g w h,stress_value_jet_congr g w h]
    exact R
  have E:=actual_general_electric_combined_Einstein B p d dd t e ee P T i j
  change EinsteinVar B.a G H _ _ i j=0
  unfold EinsteinVar at E ⊢
  rw [eqS]
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
