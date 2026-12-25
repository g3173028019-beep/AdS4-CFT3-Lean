import AdS4CFT3.DiskQESAngularFiniteHarmonicMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# True physical finite-energy zero output of a mixed angular source

A mixed cubic source can have zero frequency. Its radial response
uses the natural-center-current displacement inverse, not an
artificial axis Dirichlet condition. The exact slope equals
-t² tailMean/(1+t) on the chart. The bounded continuous tail mean
therefore gives uniform cubic UV height and an energy density
continuous on the closed chart, genuinely finite with zero limit
at both endpoints. These are the physical cutoff and measure
contracts for the zero-frequency output.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT Harmonic

theorem radial_mixed_slope_bound {j : ℝ→ℝ} (J : Continuous j):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,|slope j t|≤C*t^2 := by
  obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (mean_regular J).continuousOn
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro t T
  have A:0<1+t:=by linarith only [T.1]
  have B:0≤t^2/(1+t):=div_nonneg (sq_nonneg _) A.le
  have E:t^2/(1+t)≤t^2:=by apply (div_le_iff₀ A).mpr;nlinarith only [mul_nonneg T.1 (sq_nonneg t)]
  have F:|tailMean j t|≤|D|:=by
    have H:=HD t T
    rw [Real.norm_eq_abs] at H
    exact H.trans (le_abs_self _)
  unfold slope regularKernel;rw [max_eq_right T.1,abs_mul,abs_neg,abs_of_nonneg B]
  exact (mul_le_mul E F (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem radial_mixed_uniform_cubic {j : ℝ→ℝ} (J : Continuous j):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,|displacement j t|≤C*t^3 := by
  obtain ⟨C,C0,H⟩:=radial_mixed_slope_bound J
  refine ⟨C,C0,?_⟩
  intro t T
  have D:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=slope j) (C:=C*t^2) (fun x X=>by
    rw [uIoc_of_le T.1] at X
    have E:x∈Icc (0:ℝ) 1:=⟨X.1.le,X.2.trans T.2⟩
    rw [Real.norm_eq_abs]
    exact (H x E).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ E.1 X.2 _) C0))
  rw [sub_zero,abs_of_nonneg T.1] at D
  unfold displacement
  rw [←Real.norm_eq_abs]
  exact D.trans_eq (by ring)

def radialMixedEnergy (j : ℝ→ℝ) (t : ℝ) := radialWeight t*(slope j t)^2

theorem radial_mixed_energy_exact {j : ℝ→ℝ} {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    radialMixedEnergy j t=(1-t^2)*t^2*(tailMean j t)^2/(1+t)^2 := by
  by_cases Z:t=0
  · subst t;norm_num [radialMixedEnergy,radialWeight,ang,slope,regularKernel]
  · have A:1+t≠0:=by linarith only [T.1]
    unfold radialMixedEnergy radialWeight ang slope regularKernel
    rw [max_eq_right T.1]
    field_simp [Z,A] <;>ring

theorem radial_mixed_energy_closed_cont {j : ℝ→ℝ} (J : Continuous j):
    ContinuousOn (radialMixedEnergy j) (Icc 0 1) := by
  intro t T
  have A:ContinuousAt (fun x:ℝ=>1-x^2) t:=by fun_prop
  have B:ContinuousAt (fun x:ℝ=>x^2) t:=by fun_prop
  have D:ContinuousAt (fun x:ℝ=>(1+x)^2) t:=by fun_prop
  have C:ContinuousAt (tailMean j) t:=(mean_regular J).continuousAt
  have NZ:(1+t)^2≠0:=pow_ne_zero _ (by linarith only [T.1])
  apply (((A.mul B).mul (C.pow 2)).div D NZ).continuousWithinAt.congr
  intro x X
  exact radial_mixed_energy_exact (j:=j) X
  exact radial_mixed_energy_exact (j:=j) T

theorem radial_mixed_energy_integrable {j : ℝ→ℝ} (J : Continuous j):
    IntervalIntegrable (radialMixedEnergy j) volume 0 1 :=
  (radial_mixed_energy_closed_cont J).intervalIntegrable_of_Icc zero_le_one

theorem radial_mixed_energy_endpoints (j : ℝ→ℝ):
    radialMixedEnergy j 0=0 ∧ radialMixedEnergy j 1=0 := by
  rw [radial_mixed_energy_exact (by norm_num: (0:ℝ)∈Icc 0 1),
      radial_mixed_energy_exact (by norm_num: (1:ℝ)∈Icc 0 1)]
  norm_num

def radialMixedR (j : ℝ→ℝ) := harmonicJetR 0 (deriv (displacement j))
def radialMixedA (j : ℝ→ℝ) := harmonicJetA 0 (displacement j)

theorem radial_mixed_jets_measured {j : ℝ→ℝ} (J : Continuous j):
    Measurable (radialMixedR j) ∧ Measurable (radialMixedA j) := by
  have A:Measurable (displacement j):=(displacement_regular J).measurable
  have B:Measurable (deriv (displacement j)):=measurable_deriv _
  constructor
  · unfold radialMixedR harmonicJetR wave;fun_prop
  · unfold radialMixedA harmonicJetA waveFlux wave;fun_prop

theorem radial_mixed_quad_formula {j : ℝ→ℝ} (J : Continuous j) (x : ℝ×ℝ):
    fullQuad (radialMixedR j) (radialMixedA j) x=radialMixedEnergy j x.1/2 := by
  unfold fullQuad quadratic radialMixedR radialMixedA harmonicJetR harmonicJetA waveFlux wave radialMixedEnergy
  rw [(displacement_d J x.1).deriv]
  simp

theorem radial_mixed_measured_energy {j : ℝ→ℝ} (J : Continuous j):
    Integrable (fullQuad (radialMixedR j) (radialMixedA j)) diskMeasure := by
  letI:IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance
  obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (radial_mixed_energy_closed_cont J)
  obtain ⟨A,B⟩:=radial_mixed_jets_measured J
  have P0:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have Q0:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have M:Measurable (fullQuad (radialMixedR j) (radialMixedA j)):=by
    unfold fullQuad quadratic;fun_prop
  apply (integrable_const (|D|/2)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  rw [radial_mixed_quad_formula J,norm_div,Real.norm_ofNat]
  exact div_le_div_of_nonneg_right ((HD x.1 (Ioo_subset_Icc_self X)).trans (le_abs_self D)) (by norm_num)

#print axioms radial_mixed_uniform_cubic
#print axioms radial_mixed_energy_integrable
#print axioms radial_mixed_measured_energy
end AdS4CFT3.DiskQES
