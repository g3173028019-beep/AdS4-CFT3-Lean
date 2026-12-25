import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEFParity
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalSymmetry
/-! The only possible odd nonzero rows are vy,uy,zy and
their transposes. The symmetric metric derivative slots and
the exact traced-connection identity show they agree. -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.EFCovariant

lemma axial_odd_metric_sym (e:AxialEFComponents) (i j:Fin 4):
    axialOddMetric e i j=axialOddMetric e j i:=by
  fin_cases i <;>fin_cases j <;>simp [axialOddMetric]

lemma axial_odd_lower_sym (x s k:ℂ) (e d dd:AxialEFComponents):
    LowerSym (axialOddVariation x s k e d dd).d:=by
  intro a i j
  simp only [axialOddVariation,axialOddUnscaledH,axialOddUnscaledHD,
    axial_odd_metric_sym e i j,axial_odd_metric_sym d i j]
lemma axial_odd_lowerD_sym (x s k:ℂ) (e d dd:AxialEFComponents):
    LowerDSym (axialOddVariation x s k e d dd).dd:=by
  intro a c i j
  simp only [axialOddVariation,axialOddUnscaledH,axialOddUnscaledHD,axialOddUnscaledHDD,
    axial_odd_metric_sym e i j,axial_odd_metric_sym d i j,axial_odd_metric_sym dd i j]

lemma axial_odd_ricci_antisymmetric (b:Background) (s k:ℂ) (e d dd:AxialEFComponents) (i j:Fin 4):
    let g:=efPhysicalMetricJet b
    let h:=axialOddVariation b.x s k e d dd
    RicVar g h i j-RicVar g h j i=∑l:Fin 4,(gammaVarD g h i l j l-gammaVarD g h j l i l):=
  RicVar_antisymmetric_trace (ef_metric_lower_sym b) (ef_metric_lowerD_sym b)
    (axial_odd_lower_sym b.x s k e d dd) (axial_odd_lowerD_sym b.x s k e d dd) i j

theorem axial_odd_reflect (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    axialOddEinstein b s k e d dd 3 0=axialOddEinstein b s k e d dd 0 3∧
    axialOddEinstein b s k e d dd 3 1=axialOddEinstein b s k e d dd 1 3∧
    axialOddEinstein b s k e d dd 3 2=axialOddEinstein b s k e d dd 2 3:=by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    unfold axialOddEinstein EinsteinVar
    rw [show ∀i j:Fin 4,
      RicVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd) i j+
        3*(axialOddVariation b.x s k e d dd).h i j-
        2/b.a*stressVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd)
          (efFieldBackground b.a) (axialOddField s k e d) i j-
      (RicVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd) j i+
        3*(axialOddVariation b.x s k e d dd).h j i-
        2/b.a*stressVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd)
          (efFieldBackground b.a) (axialOddField s k e d) j i)=
      RicVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd) i j-
        RicVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd) j i+
      3*((axialOddVariation b.x s k e d dd).h i j-(axialOddVariation b.x s k e d dd).h j i)-
      2/b.a*(stressVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd)
        (efFieldBackground b.a) (axialOddField s k e d) i j-
        stressVar (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd)
        (efFieldBackground b.a) (axialOddField s k e d) j i) by intro i j;ring]
    rw [axial_odd_ricci_antisymmetric]
    simp [gammaVarD,inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
      efPhysicalMetricJet,axialOddVariation,axialOddUnscaledH,axialOddUnscaledHD,
      axialOddUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,axialOddMetric,
      axialOddGauge,efFieldBackground,axialOddField,axialOddPartial,efWave,mm,
      AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant.trans,trace,Fin.sum_univ_four]
    field_simp [a0,x0]
    ring

theorem axial_odd_all_einstein_zero (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (a0:b.a≠0) (x0:b.x≠0)
    (V:axialOddEinstein b s k e d dd 0 3=0)
    (U:axialOddEinstein b s k e d dd 1 3=0)
    (Z:axialOddEinstein b s k e d dd 2 3=0):
    ∀i j:Fin 4,axialOddEinstein b s k e d dd i j=0:=by
  obtain ⟨v,u,z⟩:=axial_odd_reflect b s k e d dd a0 x0
  have P:=axial_odd_einstein_parity b s k e d dd
  intro i j
  by_cases I:i=3
  · subst i
    fin_cases j
    · exact v.trans V
    · exact u.trans U
    · exact z.trans Z
    · exact Par2.even_indices_zero P (Or.inl ⟨rfl,rfl⟩)
  by_cases J:j=3
  · subst j
    fin_cases i
    · exact V
    · exact U
    · exact Z
    · exact False.elim (I rfl)
  exact Par2.even_indices_zero P (Or.inr ⟨I,J⟩)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
