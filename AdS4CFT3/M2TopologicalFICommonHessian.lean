import AdS4CFT3.M2UnitGNOFiniteObservables
import AdS4CFT3.M2TopologicalFIRayHessian
/-! # The physical topological-current response at finite gauge rank
The source ξ couples to one GNO unit. Its exact matter masses are
both 2ξ/k, not opposite masses normalized to one. An integrated
Ward derivative is evaluated at finite N, and only then may one use
the independently established large-rank Hessian of the axial source.
This file does not import the large-rank spectral comparison. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset

theorem axial_quadratic_homogeneity (k n:ℕ)(v:ℝ):
    rayGrade k n v 0 2 0=(v:ℂ)^2*rayGrade k n 1 0 2 0:=by
  have scaled (ρ:Perm n)(w:DVec n):
      rayTerm (csLevel k) ρ (-π*0) (-π*v) 2 0 w=
      (v:ℂ)^2*rayTerm (csLevel k) ρ (-π*0) (-π*1) 2 0 w:=by
    simp only [rayTerm,probe,char,zero_mul,mul_zero,Complex.ofReal_zero,mul_one,Complex.exp_zero,zero_add]
    push_cast;ring
  unfold rayGrade rayMoment
  simp_rw [scaled,integral_const_mul]
  rw [mul_left_comm ((v:ℂ)^2)]
  apply congrArg (fun z:ℂ=>((n.factorial:ℂ)*(k:ℂ)^n)⁻¹*z)
  rw [Finset.mul_sum];apply sum_congr rfl;intro ρ _;ring

theorem canonical_topological_hessian {k:ℕ}(hk:0<k)(n:ℕ)(nz:(partition k n 0).re≠0):
    deriv (deriv (sphereUnitTopFree k n)) 0=
      (8/(k:ℝ)^2)*deriv (deriv (singleMassFree k n)) 0:=by
  have base:spectralTwoMass k n 0 0=partition k n 0:=(both_original_mass_axes hk n 0).1
  have nz':(spectralTwoMass k n 0 0).re≠0:=by rwa [base]
  have axis:(fun m:ℝ=> -log (spectralTwoMass k n (1*m) (0*m)).re)=singleMassFree k n:=by
    funext m;rw [one_mul,zero_mul,(both_original_mass_axes hk n m).2];rfl
  have D:=log_ray_second k n (2/(k:ℝ)) (2/(k:ℝ)) nz'
  have S:=log_ray_second k n 1 0 nz'
  rw [axis] at S
  change deriv (deriv (fun t=> -log (spectralTwoMass k n ((2/(k:ℝ))*t) ((2/(k:ℝ))*t)).re)) 0=_
  rw [D,S,diagonal_true_hessian,axial_quadratic_homogeneity]
  have E(s:ℝ)(z:ℂ):((2:ℂ)*((s:ℂ)^2*z)).re=2*s^2*z.re:=by
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;>ring
  rw [E];ring

/-- Transport an actual one-axis *finite-rank Hessian* asymptotic,
not an asymptotic formula for a possibly nondifferentiable limit. -/
theorem topological_tau_of_rate {k:ℕ}(hk:0<k)
    (nz:∀n,(partition k n 0).re≠0)
    (rate:Tendsto (fun n:ℕ=>deriv (deriv (singleMassFree k n)) 0/((n:ℝ)*sqrt n)) atTop
      (𝓝 (π/3*sqrt (2*(k:ℝ))))):
    Tendsto (fun n:ℕ=>localizedTauTop k n/((n:ℝ)*sqrt n)) atTop
      (𝓝 (16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2))) :=by
  have H:=rate.const_mul (2/π^2*(8/(k:ℝ)^2))
  have val:2/π^2*(8/(k:ℝ)^2)*(π/3*sqrt (2*(k:ℝ)))=
      16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2):=by
    field_simp [pi_pos.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;>ring
  rw [val] at H
  apply H.congr;intro n;unfold localizedTauTop
  rw [canonical_topological_hessian hk n (nz n)];ring

#print axioms axial_quadratic_homogeneity
#print axioms canonical_topological_hessian
#print axioms topological_tau_of_rate
end AdS4CFT3.MassGas.TwoSource
