import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkCombinedMaxwell
import AdS4CFT3.HydroElectricRNFiniteKDyonicCombinedEinsteinLinearity
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStressBridge
/-!
# Actual full electric representative and magnetic Einstein variation

The invariant polar and axial metric readouts are the same
physical null EF background. Their coordinate first/second
jets and complete covariant Einstein rows add by the true
linearized operator identity. The actual magnetic rotation
does not alter the metric tangent; the rotation also
preserves the directly contracted covariant Maxwell stress
variation. Hence the same actual metric and rotated gauge
field obey all sixteen Einstein equations, not just a
boundary Hodge relation.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.Extremal ExtremalAxial

lemma background_metric_jet_eq {B C:Background} (x:B.x=C.x) (f:B.f=C.f)
    (d:B.fp=C.fp) (dd:B.fpp=C.fpp):efPhysicalMetricJet B=efPhysicalMetricJet C:=by
  have e:barEF B=barEF C:=by funext i j;simp [barEF,f]
  have eD:barEFD B=barEFD C:=by funext i j;simp [barEFD,d]
  have eDD:barEFDD B=barEFDD C:=by funext i j;simp [barEFDD,dd]
  unfold efPhysicalMetricJet
  rw [e,eD,eDD,x,f]

lemma actual_extremal_common_metric (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ)
    {u:ℝ} (U:u∈Ioo 0 1):
    efPhysicalMetricJet ((extremeEFInput F s ψ ψd v vd).b u)=
      efPhysicalMetricJet (axialEFBackground (F.μ*F.q) s u):=by
  let B:=(extremeEFInput F s ψ ψd v vd).b u
  let C:=axialEFBackground (F.μ*F.q) s u
  have h:B.H=C.H:=by
    change (invariantDen 3 F.K u:ℂ)=(( (F.μ*F.q)^2+12*u*(1-u):ℝ):ℂ)
    unfold invariantDen c0 ExtremePhysicalFamily.K
    push_cast
    ring
  have k:B.K=C.K:=by
    have r:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
    unfold C Background.K axialEFBackground
    dsimp only
    rw [div_pow,r]
    have A:B.a*B.q^2=(F.K:ℂ):=extreme_ef_k F s ψ ψd v vd
    rw [A]
    unfold ExtremePhysicalFamily.K
    push_cast
    ring
  have d:B.fp=C.fp:=by
    unfold Background.fp
    rw [h,k]
    rfl
  have dd:B.fpp=C.fpp:=by
    unfold Background.fpp
    rw [h,k]
    rfl
  exact background_metric_jet_eq rfl rfl d dd

lemma stress_value_jet_congr {g G:MetricJet} {h H:VariationJet}
    (x:g.g=G.g) (w:g.W=G.W) (y:h.h=H.h)
    (F D:Tensor) (i j:Fin 4):
    stressVar g h F D i j=stressVar G H F D i j:=by
  unfold stressVar squareFVar squareF inverseVar
  rw [x,w,y]

lemma polar_background_value (B:Background):
    (efPhysicalMetricJet B).g=(actualPhysicalStressJet B.x B.f).g∧
    (efPhysicalMetricJet B).W=(actualPhysicalStressJet B.x B.f).W:=by
  refine ⟨?_,rfl⟩
  funext i j
  fin_cases i <;>fin_cases j <;>simp [efPhysicalMetricJet,barEF,actualPhysicalStressJet,
    barredMetricCovar,down,AdS4CFT3.Planar.Mix.sym] <;>ring

lemma physical_combined_variation_value (x s k:ℂ) (p d dd:EFComponents) (t e ee:AxialEFComponents):
    (variationPlus (efPhysicalVariationJet x s k p d dd) (axialOddVariation x s k t e ee)).h=
      (actualPhysicalTangentJet x (combinedH p t)).h:=by
  funext i j
  change efMetricPert p i j/x^2+axialOddMetric t i j/x^2=(combinedH p t).entry i j/x^2
  rw [combined_h_components]
  unfold efMetricPert
  ring

theorem actual_electric_combined_Einstein {s k:ℂ} (B:Background) (a:B.a=3)
    (p d dd:EFComponents) (t e ee:AxialEFComponents)
    (P:∀i j:Fin 4,efEinsteinResidual B s k p d dd i j=0)
    (T:∀i j:Fin 4,axialOddEinstein B s k t e ee i j=0):
    let G:=efPhysicalMetricJet B
    let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd)
      (axialOddVariation B.x s k t e ee)
    let Q:=combinedPair 3 B.f s k p d t e
    ∀i j:Fin 4,EinsteinVar 3 G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo 3 0))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j=0:=by
  dsimp only
  have F0:AdS4CFT3.Planar.Dyon.entry (chargeTwo 3 0)=efFieldBackground B.a:=by
    rw [a]
    funext i j
    fin_cases i <;>fin_cases j <;>simp [AdS4CFT3.Planar.Dyon.entry,chargeTwo,efFieldBackground]
  have F1:AdS4CFT3.Planar.Dyon.entry (combinedPair 3 B.f s k p d t e).F=
      tensorPlus (efFieldPert s k p d) (axialOddField s k t e):=by
    funext i j
    exact combined_field_matrix s k p d t e i j
  intro i j
  rw [F0,F1,←a,EinsteinVar_plus]
  change efEinsteinResidual B s k p d dd i j+axialOddEinstein B s k t e ee i j=0
  rw [P i j,T i j,add_zero]

theorem actual_combined_rotated_Einstein {s k:ℂ} (B:Background) (a:B.a=3) (x0:B.x≠0)
    (p d dd:EFComponents) (t e ee:AxialEFComponents) (c b:ℂ) (angle:c^2+b^2=1)
    (P:∀i j:Fin 4,efEinsteinResidual B s k p d dd i j=0)
    (T:∀i j:Fin 4,axialOddEinstein B s k t e ee i j=0):
    let G:=efPhysicalMetricJet B
    let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd)
      (axialOddVariation B.x s k t e ee)
    let Q:=rotate c b (combinedPair 3 B.f s k p d t e)
    ∀i j:Fin 4,EinsteinVar 3 G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*3) (b*3)))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j=0:=by
  let G:=efPhysicalMetricJet B
  let H:=variationPlus (efPhysicalVariationJet B.x s k p d dd) (axialOddVariation B.x s k t e ee)
  let Q:=combinedPair 3 B.f s k p d t e
  let X:=combinedH p t
  change ∀i j:Fin 4,EinsteinVar 3 G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*3) (b*3)))
      (AdS4CFT3.Planar.Dyon.entry (rotate c b Q).F) i j=0
  intro i j
  have J:Q.J=actualDensityTangent B.f 3 0 X Q.F:=combined_density_actual 3 B.f s k p d t e
  have qeq:actualFieldTangentPair B.f 3 0 X Q.F=Q:=by
    unfold actualFieldTangentPair
    rw [←J]
  obtain ⟨g,w⟩:=polar_background_value B
  have h:H.h=(actualPhysicalTangentJet B.x X).h:=physical_combined_variation_value B.x s k p d dd t e ee
  have R:=actual_covariant_stress_duality x0 B.f 3 c b X Q.F angle i j
  rw [qeq] at R
  have eqS:stressVar G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*3) (b*3)))
      (AdS4CFT3.Planar.Dyon.entry (rotate c b Q).F) i j=
    stressVar G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo 3 0))
      (AdS4CFT3.Planar.Dyon.entry Q.F) i j:=by
    rw [stress_value_jet_congr g w h,stress_value_jet_congr g w h]
    exact R
  have E:=actual_electric_combined_Einstein B a p d dd t e ee P T i j
  change EinsteinVar 3 G H _ _ i j=0
  unfold EinsteinVar at E ⊢
  rw [eqS]
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
