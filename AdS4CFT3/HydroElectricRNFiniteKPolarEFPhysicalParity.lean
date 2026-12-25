import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantResidualParity
import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
/-!
# Actual EF parity in the null chart

Both the full barred background and the regular polar metric
variation have even y reflection, including their differentiated
jets. Consequently every mixed y component of the directly
contracted Einstein-Maxwell residual vanishes by the general
reflection theorem, without repeatedly expanding six large
zero expressions.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

lemma barEF_parity (b:Background):Par2 1 (barEF b):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [barEF,sig]
lemma barEFD_parity (b:Background):Par2 1 (barEFD b):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [barEFD,sig]
lemma barEFDD_parity (b:Background):Par2 1 (barEFDD b):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [barEFDD,sig]
lemma barredInverse_parity (f:ℂ):Par2 1 (barredEFInverse f):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [barredEFInverse,sig]
lemma metricPert_parity (e:EFComponents):Par2 1 (efMetricPert e):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [efMetricPert,invariantMetricMatrix,sig]

lemma physicalMetric_parity (b:Background):ParMetric (efPhysicalMetricJet b):=by
  constructor
  · intro i j
    unfold efPhysicalMetricJet
    have E:=barEF_parity b i j
    linear_combination (norm:=ring) E/b.x^2
  · intro i j
    unfold efPhysicalMetricJet
    have E:=barredInverse_parity b.f i j
    linear_combination (norm:=ring) b.x^2*E
  · intro a i j
    by_cases X:a=1
    · subst a
      simp only [efPhysicalMetricJet,if_true]
      have P:=barEFD_parity b i j
      have Q:=barEF_parity b i j
      have k:sig 1=1:=by norm_num [sig]
      rw [k]
      linear_combination (norm:=ring) P/b.x^2-2*Q/b.x^3
    · simp [efPhysicalMetricJet,X]
  · intro a c i j
    by_cases X:a=1∧c=1
    · obtain ⟨rfl,rfl⟩:=X
      simp only [efPhysicalMetricJet,and_self,if_true]
      have P:=barEFDD_parity b i j
      have Q:=barEFD_parity b i j
      have R:=barEF_parity b i j
      have k:sig 1=1:=by norm_num [sig]
      rw [k]
      linear_combination (norm:=ring) P/b.x^2-4*Q/b.x^3+6*R/b.x^4
    · simp [efPhysicalMetricJet,X]

lemma unscaledH_parity (x:ℂ) (e:EFComponents):Par2 1 (efUnscaledH x e):=by
  intro i j
  unfold efUnscaledH
  linear_combination (norm:=ring) (metricPert_parity e i j)/x^2
lemma unscaledHD_parity (x:ℂ) (e d:EFComponents):Par2 1 (efUnscaledHD x e d):=by
  intro i j
  unfold efUnscaledHD
  linear_combination (norm:=ring) (metricPert_parity d i j)/x^2-2*(metricPert_parity e i j)/x^3
lemma unscaledHDD_parity (x:ℂ) (e d dd:EFComponents):Par2 1 (efUnscaledHDD x e d dd):=by
  intro i j
  unfold efUnscaledHDD
  linear_combination (norm:=ring) (metricPert_parity dd i j)/x^2-4*(metricPert_parity d i j)/x^3+
    6*(metricPert_parity e i j)/x^4

lemma physicalVariation_parity (x s k:ℂ) (e d dd:EFComponents):
    ParVariation (efPhysicalVariationJet x s k e d dd):=by
  constructor
  · exact unscaledH_parity x e
  · intro a i j
    have G:=unscaledH_parity x e i j
    have D:=unscaledHD_parity x e d i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>simp [efPhysicalVariationJet,efWave,s0,s1,s2,s3]
    all_goals first
      | (linear_combination (norm:=ring) s*G;done)
      | (linear_combination (norm:=ring) k*G;done)
      | (linear_combination (norm:=ring) D;done)
  · intro a c i j
    have G:=unscaledH_parity x e i j
    have D:=unscaledHD_parity x e d i j
    have E:=unscaledHDD_parity x e d dd i j
    have s0:sig 0=1:=by norm_num [sig]
    have s1:sig 1=1:=by norm_num [sig]
    have s2:sig 2=1:=by norm_num [sig]
    have s3:sig 3= -1:=by norm_num [sig]
    fin_cases a <;>fin_cases c <;>simp [efPhysicalVariationJet,efWave,s0,s1,s2,s3]
    all_goals first
      | (linear_combination (norm:=ring) s^2*G;done)
      | (linear_combination (norm:=ring) k^2*G;done)
      | (linear_combination (norm:=ring) s*k*G;done)
      | (linear_combination (norm:=ring) s*D;done)
      | (linear_combination (norm:=ring) k*D;done)
      | (linear_combination (norm:=ring) E;done)
lemma efFieldBackground_parity (a:ℂ):Par2 1 (efFieldBackground a):=by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [efFieldBackground,sig]
lemma efFieldPert_parity (s k:ℂ) (e d:EFComponents):Par2 1 (efFieldPert s k e d):=by
  intro i j
  fin_cases i <;>fin_cases j <;>
    simp [efFieldPert,efGaugePartialJet,invariantMaxwellVector,sig]

theorem efEinsteinResidual_parity (b:Background) (s k:ℂ) (e d dd:EFComponents):
    Par2 1 (efEinsteinResidual b s k e d dd):=
  EinsteinVar_parity b.a (physicalMetric_parity b) (physicalVariation_parity b.x s k e d dd)
    (efFieldBackground_parity b.a) (efFieldPert_parity s k e d)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
