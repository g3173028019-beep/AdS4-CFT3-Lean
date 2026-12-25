import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorRows
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalSymmetry
/-! Tensor reflection sign, metric symmetry and exact
vanishing of the remaining reflected Einstein rows. -/
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.EFCovariant

lemma homogeneous_tensor_metric_parity (H:ℂ):Par2 (-1) (homogeneousTensorMatrix H):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [homogeneousTensorMatrix,sig]
lemma homogeneous_tensor_H_parity (x H:ℂ):Par2 (-1) (homogeneousTensorH x H):=by
  intro i j;unfold homogeneousTensorH
  linear_combination (norm:=ring) (homogeneous_tensor_metric_parity H i j)/x^2
lemma homogeneous_tensor_HD_parity (x H D:ℂ):Par2 (-1) (homogeneousTensorHD x H D):=by
  intro i j;unfold homogeneousTensorHD
  linear_combination (norm:=ring) (homogeneous_tensor_metric_parity D i j)/x^2-
    2*(homogeneous_tensor_metric_parity H i j)/x^3
lemma homogeneous_tensor_HDD_parity (x H D DD:ℂ):Par2 (-1) (homogeneousTensorHDD x H D DD):=by
  intro i j;unfold homogeneousTensorHDD
  linear_combination (norm:=ring) (homogeneous_tensor_metric_parity DD i j)/x^2-
    4*(homogeneous_tensor_metric_parity D i j)/x^3+6*(homogeneous_tensor_metric_parity H i j)/x^4

lemma homogeneous_tensor_variation_parity (x s H D DD:ℂ):
    SignedVariation (-1) (homogeneousTensorVariation x s H D DD):=by
  constructor
  · exact homogeneous_tensor_H_parity x H
  · intro a i j
    have P:=homogeneous_tensor_H_parity x H i j
    have Q:=homogeneous_tensor_HD_parity x H D i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>simp [homogeneousTensorVariation,efWave,s0,s1,s2,s3]
    all_goals
      first
      | linear_combination (norm:=ring) s*P;done
      | linear_combination (norm:=ring) Q;done
  · intro a c i j
    have P:=homogeneous_tensor_H_parity x H i j
    have Q:=homogeneous_tensor_HD_parity x H D i j
    have R:=homogeneous_tensor_HDD_parity x H D DD i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>fin_cases c <;>simp [homogeneousTensorVariation,efWave,s0,s1,s2,s3]
    all_goals
      first
      | linear_combination (norm:=ring) s^2*P;done
      | linear_combination (norm:=ring) s*Q;done
      | linear_combination (norm:=ring) R;done

lemma homogeneous_tensor_einstein_parity (b:Background) (s H D DD:ℂ):
    Par2 (-1) (homogeneousTensorEinstein b s H D DD):=
  signed_EinsteinVar b.a (physicalMetric_parity b) (homogeneous_tensor_variation_parity b.x s H D DD)
    (efFieldBackground_parity b.a) (fun i j=>by simp)

lemma homogeneous_tensor_metric_sym (H:ℂ) (i j:Fin 4):
    homogeneousTensorMatrix H i j=homogeneousTensorMatrix H j i:=by
  fin_cases i <;>fin_cases j <;>simp [homogeneousTensorMatrix]
lemma homogeneous_tensor_lower_sym (x s H D DD:ℂ):
    LowerSym (homogeneousTensorVariation x s H D DD).d:=by
  intro a i j
  simp only [homogeneousTensorVariation,homogeneousTensorH,homogeneousTensorHD,
    homogeneous_tensor_metric_sym H i j,homogeneous_tensor_metric_sym D i j]
lemma homogeneous_tensor_lowerD_sym (x s H D DD:ℂ):
    LowerDSym (homogeneousTensorVariation x s H D DD).dd:=by
  intro a c i j
  simp only [homogeneousTensorVariation,homogeneousTensorH,homogeneousTensorHD,homogeneousTensorHDD,
    homogeneous_tensor_metric_sym H i j,homogeneous_tensor_metric_sym D i j,homogeneous_tensor_metric_sym DD i j]

lemma homogeneous_tensor_ricci_trace (b:Background) (s H D DD:ℂ) (i j:Fin 4):
    let g:=efPhysicalMetricJet b
    let h:=homogeneousTensorVariation b.x s H D DD
    RicVar g h i j-RicVar g h j i=∑l:Fin 4,(gammaVarD g h i l j l-gammaVarD g h j l i l):=
  RicVar_antisymmetric_trace (ef_metric_lower_sym b) (ef_metric_lowerD_sym b)
    (homogeneous_tensor_lower_sym b.x s H D DD) (homogeneous_tensor_lowerD_sym b.x s H D DD) i j

theorem homogeneous_tensor_reflect (b:Background) (s H D DD:ℂ) (a0:b.a≠0) (x0:b.x≠0):
    homogeneousTensorEinstein b s H D DD 3 0=homogeneousTensorEinstein b s H D DD 0 3∧
    homogeneousTensorEinstein b s H D DD 3 1=homogeneousTensorEinstein b s H D DD 1 3∧
    homogeneousTensorEinstein b s H D DD 3 2=homogeneousTensorEinstein b s H D DD 2 3:=by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    unfold homogeneousTensorEinstein EinsteinVar
    rw [show ∀i j:Fin 4,
      RicVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) i j+
      3*(homogeneousTensorVariation b.x s H D DD).h i j-
      2/b.a*stressVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) (efFieldBackground b.a) 0 i j-
      (RicVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) j i+
      3*(homogeneousTensorVariation b.x s H D DD).h j i-
      2/b.a*stressVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) (efFieldBackground b.a) 0 j i)=
      RicVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) i j-
      RicVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) j i+
      3*((homogeneousTensorVariation b.x s H D DD).h i j-(homogeneousTensorVariation b.x s H D DD).h j i)-
      2/b.a*(stressVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) (efFieldBackground b.a) 0 i j-
      stressVar (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD) (efFieldBackground b.a) 0 j i) by intro i j;ring]
    rw [homogeneous_tensor_ricci_trace]
    simp [gammaVarD,inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareF,squareFVar,
      efPhysicalMetricJet,homogeneousTensorVariation,homogeneousTensorH,homogeneousTensorHD,
      homogeneousTensorHDD,barEF,barEFD,barEFDD,barredEFInverse,homogeneousTensorMatrix,
      efFieldBackground,efWave,mm,AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant.trans,
      trace,Fin.sum_univ_four]
    <;>field_simp [a0,x0] <;>ring

theorem homogeneous_tensor_all_zero (b:Background) (s H D DD:ℂ) (a0:b.a≠0) (x0:b.x≠0)
    (Z:homogeneousTensorResidual b s H D DD=0):
    ∀i j:Fin 4,homogeneousTensorEinstein b s H D DD i j=0:=by
  obtain ⟨V,U⟩:=homogeneous_tensor_direct_vy_uy b s H D DD a0 x0
  have W:homogeneousTensorEinstein b s H D DD 2 3=0:=(homogeneous_tensor_direct_zy b s H D DD a0 x0).trans Z
  obtain ⟨v,u,w⟩:=homogeneous_tensor_reflect b s H D DD a0 x0
  have P:=homogeneous_tensor_einstein_parity b s H D DD
  intro i j
  by_cases I:i=3
  · subst i
    fin_cases j
    · exact v.trans V
    · exact u.trans U
    · exact w.trans W
    · exact Par2.even_indices_zero P (Or.inl ⟨rfl,rfl⟩)
  by_cases J:j=3
  · subst j
    fin_cases i
    · exact V
    · exact U
    · exact W
    · exact False.elim (I rfl)
  exact Par2.even_indices_zero P (Or.inr ⟨I,J⟩)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
