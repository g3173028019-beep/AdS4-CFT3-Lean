import AdS4CFT3.DiskQESAngularPhaseFeedbackShape

/-!
# Exact scalar linearity of each true physical angular Green inverse

The axisymmetric, exceptional dipole and ordinary Jacobi
response formulas all derive from actual integrals of their
source. Scaling an incoming source scales the actual full
radial response by the same factor, including the exact
normalizations at the exceptional frequencies. This is
used for an actual finite-rank bulk-state susceptibility
matrix, not a formal abstract response operator.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem displacement_source_scale (c : ℝ) (j : ℝ→ℝ):
    displacement (fun t=>c*j t)=fun t=>c*displacement j t := by
  have E:∀t,slope (fun x=>c*j x) t=c*slope j t:=by
    intro t;unfold slope tailMean
    rw [intervalIntegral.integral_const_mul];ring
  funext t;unfold displacement
  simp_rw [E,intervalIntegral.integral_const_mul]

theorem ordinary_response_source_scale (n c : ℝ) (j : ℝ→ℝ):
    response n (fun t=>c*j t)=fun t=>c*response n j t := by
  have A:∀t,fromRim n (fun x=>c*j x) t=c*fromRim n j t:=by
    intro t;unfold fromRim
    simp_rw [show ∀x,anchorMode n x*(c*j x)=c*(anchorMode n x*j x) from fun x=>by ring]
    rw [intervalIntegral.integral_const_mul]
  have B:∀t,toAxis n (fun x=>c*j x) t=c*toAxis n j t:=by
    intro t;unfold toAxis
    simp_rw [show ∀x,Renyi.Disk.U n x*(c*j x)=c*(Renyi.Disk.U n x*j x) from fun x=>by ring]
    rw [intervalIntegral.integral_const_mul]
  funext t;unfold response;rw [A,B];ring

theorem dipole_response_source_scale (c : ℝ) (j : ℝ→ℝ):
    Dipole.response (fun t=>c*j t)=fun t=>c*Dipole.response j t := by
  have A:∀t,Dipole.fromRim (fun x=>c*j x) t=c*Dipole.fromRim j t:=by
    intro t;unfold Dipole.fromRim
    simp_rw [show ∀x,Dipole.rimMode x*(c*j x)=c*(Dipole.rimMode x*j x) from fun x=>by ring]
    rw [intervalIntegral.integral_const_mul]
  have B:∀t,Dipole.toAxis (fun x=>c*j x) t=c*Dipole.toAxis j t:=by
    intro t;unfold Dipole.toAxis
    simp_rw [show ∀x,Dipole.axisMode x*(c*j x)=c*(Dipole.axisMode x*j x) from fun x=>by ring]
    rw [intervalIntegral.integral_const_mul]
  funext t;unfold Dipole.response;rw [A,B];ring

theorem nonnegative_leading_response_source_scale (n : ℕ) (c : ℝ) (j : ℝ→ℝ):
    nonnegativeLeadingResponse n (fun t=>c*j t)=fun t=>c*nonnegativeLeadingResponse n j t := by
  by_cases E:n=0
  · simp only [nonnegativeLeadingResponse,E,if_pos rfl];exact displacement_source_scale c j
  · by_cases F:n=1
    · simp only [nonnegativeLeadingResponse,positiveLeadingResponse,E,F,if_neg,if_pos];exact dipole_response_source_scale c j
    · simp only [nonnegativeLeadingResponse,positiveLeadingResponse,E,F,if_neg];exact ordinary_response_source_scale n c j

theorem interior_source_scale {j : ℝ→ℝ} (J : InteriorSource j) (c : ℝ):InteriorSource (fun t=>c*j t) := by
  refine ⟨J.continuous.const_mul c,?_⟩
  apply Set.Subset.trans ?_ J.support
  apply closure_mono
  intro t T
  change c*j t≠0 at T
  exact fun E=>T (by rw [E,mul_zero])

#print axioms nonnegative_leading_response_source_scale
end AdS4CFT3.DiskQES.Angular
