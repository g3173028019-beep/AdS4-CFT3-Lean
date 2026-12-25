import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticFrequency
import Mathlib.Analysis.Calculus.DSlope

/-!
# Removable frequency singularity of the original stationary shift at an ordinary center

For a holomorphic raw stationary five-field seed w(z),
if its actual zero-frequency shift is zero (as the
undivided Einstein mixed equation requires), the quotient
J(z)/z has a canonical holomorphic continuation at 0:
the differentiated slope of the raw shift. The center
initial data of the frequency-regularized radial flow
can therefore be analytic through zero without assigning
an arbitrary zero value to the divided shift.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

def regularizedCenter (w:ℂ→Cell) (z:ℂ):Cell:=
  pack (w z 0) (dslope (fun y=>w y 1) 0 z) (w z 2) (w z 3) (w z 4)

theorem regularized_center_analytic {w:ℂ→Cell}
    (A:AnalyticAt ℂ w 0):AnalyticAt ℂ (regularizedCenter w) 0:=by
  have H:=analyticAt_pi_iff.mp A
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact H 0
  · exact (H 1).dslope 0
  · exact H 2
  · exact H 3
  · exact H 4

theorem regularized_center_shift_derivative (w:ℂ→Cell):
    regularizedCenter w 0 1=deriv (fun y=>w y 1) 0:=dslope_same _ _

theorem regularized_center_recovers_raw {w:ℂ→Cell} (zero:w 0 1=0) (z:ℂ):
    scaleShift z (regularizedCenter w z)=w z:=by
  funext i
  fin_cases i
  · rfl
  · change z*dslope (fun y=>w y 1) 0 z=w z 1
    simpa only [sub_zero,smul_eq_mul,zero] using sub_smul_dslope (fun y=>w y 1) 0 z
  · rfl
  · rfl
  · rfl

theorem regularized_center_eq_division {w:ℂ→Cell} (zero:w 0 1=0) {z:ℂ} (zn:z≠0):
    regularizedCenter w z=unscaleShift z (w z):=by
  rw [←regularized_center_recovers_raw zero z,shift_left_inverse zn]

theorem true_mixed_static_shift_zero (r d s γ l:ℂ) (u:Cell)
    (rn:r≠0) (dn:d≠0) (ln:l≠0)
    (mixed:l*d*u 1/(2*r^2)=0):u 1=0:=by
  have n:2*r^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  have e:l*d*u 1=0:=(div_eq_zero_iff.mp mixed).resolve_right n
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero ln dn)

theorem true_regularized_center_at_static {w:ℂ→Cell} (A:AnalyticAt ℂ w 0)
    {r d l:ℂ} (rn:r≠0) (dn:d≠0) (ln:l≠0)
    (mixed:l*d*w 0 1/(2*r^2)=0):
    AnalyticAt ℂ (regularizedCenter w) 0 ∧
      (∀z,scaleShift z (regularizedCenter w z)=w z)∧
      regularizedCenter w 0 1=deriv (fun y=>w y 1) 0:=by
  have zero:=true_mixed_static_shift_zero r d 0 0 l (w 0) rn dn ln mixed
  exact ⟨regularized_center_analytic A,regularized_center_recovers_raw zero,regularized_center_shift_derivative w⟩

#print axioms true_regularized_center_at_static
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
