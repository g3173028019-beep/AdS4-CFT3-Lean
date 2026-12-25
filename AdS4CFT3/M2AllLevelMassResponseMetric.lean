import AdS4CFT3.M2TopologicalFICommonHessian
/-! # Current response on the full real two-mass tangent plane
The signed physical Fourier distribution is not assumed to be a positive
matrix measure at nonzero source. At zero source the discrete independent
reflections and transposition nevertheless suffice to fix the complete
quadratic form. Polarization gives the off-diagonal coefficients, and in
particular the anti-diagonal flavor source has zero mixed susceptibility
with the unit-GNO FI source. Higher orders need not be rotationally
invariant. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset

def realMassCurvature (k n:ℕ)(a b:ℝ):ℝ:=
  deriv (deriv (fun t=> -log (spectralTwoMass k n (a*t) (b*t)).re)) 0

theorem all_physical_quadratic_rays (k n:ℕ)(a b:ℝ):
    rayGrade k n a b 2 0=((a:ℂ)^2+(b:ℂ)^2)*rayGrade k n 1 0 2 0:=by
  have same:(fun t=>spectralTwoMass k n ((-a)*t) (b*t))=
      (fun t=>spectralTwoMass k n (a*t) (b*t)):=by
    funext t;rw [neg_mul];exact (independent_even_masses k n _ _).1
  have swap:(fun t=>spectralTwoMass k n (0*t) (b*t))=
      (fun t=>spectralTwoMass k n (b*t) (0*t)):=funext (fun t=>exact_level_mass_transposition k n _ _)
  have p:=congrArg (fun f:ℝ→ℂ=>deriv (deriv f) 0) same
  have s:=congrArg (fun f:ℝ→ℂ=>deriv (deriv f) 0) swap
  simp only [physical_ray_hessian] at p s
  have H:=finite_rank_parallelogram k n a b
  rw [p,s,axial_quadratic_homogeneity k n a,axial_quadratic_homogeneity k n b] at H
  linear_combination H/2

theorem full_origin_mass_response {k:ℕ}(hk:0<k)(n:ℕ)(nz:(partition k n 0).re≠0)(a b:ℝ):
    realMassCurvature k n a b=(a^2+b^2)*deriv (deriv (singleMassFree k n)) 0:=by
  let z:=(spectralTwoMass k n 0 0).re
  have nz':z≠0:=by dsimp [z];rwa [(both_original_mass_axes hk n 0).1]
  have axis:(fun t:ℝ=> -log (spectralTwoMass k n (1*t) (0*t)).re)=singleMassFree k n:=by
    funext t;rw [one_mul,zero_mul,(both_original_mass_axes hk n t).2];rfl
  rw [realMassCurvature,log_ray_second k n a b nz',←axis,log_ray_second k n 1 0 nz',all_physical_quadratic_rays]
  have pull:(((a:ℂ)^2+(b:ℂ)^2)*rayGrade k n 1 0 2 0).re=(a^2+b^2)*(rayGrade k n 1 0 2 0).re:=by
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;>ring
  rw [pull];ring

/-- Normalized polarization convention B(v,w)=(Q(v+w)-Q(v-w))/4.
The Q's in this definition are genuine second derivatives, not formal coefficients. -/
def currentBilinear (k n:ℕ)(a b c e:ℝ):ℝ:=
  (realMassCurvature k n (a+c) (b+e)-realMassCurvature k n (a-c) (b-e))/4

theorem measured_flavor_metric {k:ℕ}(hk:0<k)(n:ℕ)(nz:(partition k n 0).re≠0)(a b c e:ℝ):
    currentBilinear k n a b c e=(a*c+b*e)*deriv (deriv (singleMassFree k n)) 0:=by
  rw [currentBilinear,full_origin_mass_response hk n nz,full_origin_mass_response hk n nz];ring

theorem topological_mixing_with_antisymmetric_mass {k:ℕ}(hk:0<k)(n:ℕ)(nz:(partition k n 0).re≠0)(a:ℝ):
    currentBilinear k n (2/k) (2/k) a (-a)=0:=by
  rw [measured_flavor_metric hk n nz];ring

theorem topological_by_axis_current {k:ℕ}(hk:0<k)(n:ℕ)(nz:(partition k n 0).re≠0):
    currentBilinear k n (2/k) (2/k) 1 0=
      (2/(k:ℝ))*deriv (deriv (singleMassFree k n)) 0:=by
  rw [measured_flavor_metric hk n nz];ring

#print axioms full_origin_mass_response
#print axioms measured_flavor_metric
end AdS4CFT3.MassGas.TwoSource
