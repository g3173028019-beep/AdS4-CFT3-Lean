import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSignedParity
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinRows
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalParity
/-! Odd physical EF jets have the opposite reflection sign
to the fixed electric background. -/
noncomputable section
set_option maxHeartbeats 400000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.EFCovariant

lemma axial_odd_metric_parity (e:AxialEFComponents):Par2 (-1) (axialOddMetric e):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [axialOddMetric,sig]
lemma axial_odd_H_parity (x:ℂ) (e:AxialEFComponents):Par2 (-1) (axialOddUnscaledH x e):=by
  intro i j
  unfold axialOddUnscaledH
  linear_combination (norm:=ring) (axial_odd_metric_parity e i j)/x^2
lemma axial_odd_HD_parity (x:ℂ) (e d:AxialEFComponents):Par2 (-1) (axialOddUnscaledHD x e d):=by
  intro i j
  unfold axialOddUnscaledHD
  linear_combination (norm:=ring) (axial_odd_metric_parity d i j)/x^2-
    2*(axial_odd_metric_parity e i j)/x^3
lemma axial_odd_HDD_parity (x:ℂ) (e d dd:AxialEFComponents):Par2 (-1) (axialOddUnscaledHDD x e d dd):=by
  intro i j
  unfold axialOddUnscaledHDD
  linear_combination (norm:=ring) (axial_odd_metric_parity dd i j)/x^2-
    4*(axial_odd_metric_parity d i j)/x^3+6*(axial_odd_metric_parity e i j)/x^4

lemma axial_odd_variation_parity (x s k:ℂ) (e d dd:AxialEFComponents):
    SignedVariation (-1) (axialOddVariation x s k e d dd):=by
  constructor
  · exact axial_odd_H_parity x e
  · intro a i j
    have G:=axial_odd_H_parity x e i j
    have D:=axial_odd_HD_parity x e d i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>simp [axialOddVariation,efWave,s0,s1,s2,s3]
    all_goals first
      | (linear_combination (norm:=ring) s*G;done)
      | (linear_combination (norm:=ring) k*G;done)
      | (linear_combination (norm:=ring) D;done)
  · intro a c i j
    have G:=axial_odd_H_parity x e i j
    have D:=axial_odd_HD_parity x e d i j
    have E:=axial_odd_HDD_parity x e d dd i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>fin_cases c <;>simp [axialOddVariation,efWave,s0,s1,s2,s3]
    all_goals first
      | (linear_combination (norm:=ring) s^2*G;done)
      | (linear_combination (norm:=ring) k^2*G;done)
      | (linear_combination (norm:=ring) s*k*G;done)
      | (linear_combination (norm:=ring) s*D;done)
      | (linear_combination (norm:=ring) k*D;done)
      | (linear_combination (norm:=ring) E;done)

lemma axial_odd_field_parity (s k:ℂ) (e d:AxialEFComponents):
    Par2 (-1) (axialOddField s k e d):=by
  intro i j
  fin_cases i <;>fin_cases j <;>
    simp [axialOddField,axialOddPartial,axialOddGauge,efWave,sig]

theorem axial_odd_einstein_parity (b:Background) (s k:ℂ) (e d dd:AxialEFComponents):
    Par2 (-1) (axialOddEinstein b s k e d dd):=
  signed_EinsteinVar b.a (physicalMetric_parity b) (axial_odd_variation_parity b.x s k e d dd)
    (efFieldBackground_parity b.a) (axial_odd_field_parity s k e d)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
