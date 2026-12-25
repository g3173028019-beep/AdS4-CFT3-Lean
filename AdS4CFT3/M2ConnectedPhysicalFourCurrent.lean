import AdS4CFT3.M2TwoCurrentQuarticPolarization
import AdS4CFT3.M2UnitGNOCurrentLimitCore
import AdS4CFT3.M2AllLevelMassResponseMetric
/-! # Connected four-current response of the actual finite-rank FI source
The signed Fourier integral gives moments of Z, but the sphere free
energy generates cumulants. Evenness kills the mean electric charge;
the subtraction of three copies of the two disconnected responses is
essential for the observable. Only positivity at the undeformed
physical origin is needed, never positivity at nonzero source. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror M2ConnectedMass Real Filter
private def normalizedJet (f:ℕ→ℝ→ℝ)(j:ℕ)(t:ℝ):ℝ:=f j t/f 0 t

private theorem ratio_step (f:ℕ→ℝ→ℝ)(D:∀j t,HasDerivAt (f j) (f (j+1) t) t)
    (j:ℕ)(t:ℝ)(nz:f 0 t≠0):HasDerivAt (normalizedJet f j)
      (normalizedJet f (j+1) t-normalizedJet f j t*normalizedJet f 1 t) t:=by
  apply ((D j t).div (D 0 t) nz).congr_deriv
  unfold normalizedJet;norm_num;field_simp [nz] <;>ring

private theorem connected_four_at_stationary (f:ℕ→ℝ→ℝ)(D:∀j t,HasDerivAt (f j) (f (j+1) t) t)
    (nz:f 0 0≠0)(zero:f 1 0=0):
    iteratedDeriv 4 (fun t=>Real.log (f 0 t)) 0=f 4 0/f 0 0-3*(f 2 0/f 0 0)^2:=by
  let R:=normalizedJet f
  let Q(t:ℝ):ℝ:=R 2 t-(R 1 t)^2
  let T(t:ℝ):ℝ:=R 3 t-3*(R 1 t)*(R 2 t)+2*(R 1 t)^3
  have near:∀ᶠt in 𝓝 0,f 0 t≠0:=(D 0 0).continuousAt.eventually_ne nz
  have one:deriv (fun t=>Real.log (f 0 t))=ᶠ[𝓝 0] R 1:=by
    filter_upwards [near] with t ht;exact ((D 0 t).log ht).deriv
  have two:deriv (R 1)=ᶠ[𝓝 0] Q:=by
    filter_upwards [near] with t ht
    simpa only [R,Q,pow_two] using (ratio_step f D 1 t ht).deriv
  have three:deriv Q=ᶠ[𝓝 0] T:=by
    filter_upwards [near] with t ht
    have u:HasDerivAt Q (T t) t:=by
      apply ((ratio_step f D 2 t ht).sub ((ratio_step f D 1 t ht).pow 2)).congr_deriv
      dsimp only [T,R];norm_num;ring
    exact u.deriv
  have r0:R 1 0=0:=by simp [R,normalizedJet,zero]
  have d1:=ratio_step f D 1 0 nz
  have d2:=ratio_step f D 2 0 nz
  have d3:=ratio_step f D 3 0 nz
  have four:HasDerivAt T (R 4 0-3*(R 2 0)^2) 0:=by
    apply ((d3.sub ((d1.const_mul 3).mul d2)).add ((d1.pow 3).const_mul 2)).congr_deriv
    change (R 4 0-R 3 0*R 1 0)-(3*(R 2 0-R 1 0*R 1 0)*R 2 0+(3*R 1 0)*(R 3 0-R 2 0*R 1 0))+
      2*(3*(R 1 0)^2*(R 2 0-R 1 0*R 1 0))=_
    rw [r0];ring
  change iteratedDeriv (((((0:ℕ)+1)+1)+1)+1) (fun t=>Real.log (f 0 t)) 0=_
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [one.deriv.deriv.deriv_eq,two.deriv.deriv_eq,three.deriv_eq,four.deriv];rfl

/-- The value is independent of possible zeros of the oscillatory two-mass
partition away from t=0. -/
theorem original_ray_connected_four {k:ℕ}(hk:0<k)(n:ℕ)(a b:ℝ):
    iteratedDeriv 4 (fun t=>Real.log (spectralTwoMass k n (a*t) (b*t)).re) 0=
      (rayGrade k n a b 4 0).re/(partition k n 0).re-
        3*((rayGrade k n a b 2 0).re/(partition k n 0).re)^2:=by
  let f(j:ℕ)(t:ℝ):ℝ:=(rayGrade k n a b j t).re
  have D(j:ℕ)(t:ℝ):HasDerivAt (f j) (f (j+1) t) t:=physical_real_ray_step k n a b j t
  have base:f 0 0=(partition k n 0).re:=by
    simp only [f,canonical_zero_ray,mul_zero,(both_original_mass_axes hk n 0).1]
  have even(t:ℝ):f 0 (-t)=f 0 t:=by
    simp only [f,canonical_zero_ray,mul_neg,(independent_even_masses k n _ _).1,(independent_even_masses k n _ _).2]
  have s:=connected_four_at_stationary f D (by rw [base];exact (M2AllRankOrdered.original_zero_mass_strictly_positive hk n).ne')
    (derivative_of_even_at_origin even (D 0 0))
  rw [base] at s
  simpa only [f,canonical_zero_ray] using s

def connectedFourTensor (k n:ℕ)(a b:ℝ):ℝ:=
  iteratedDeriv 4 (fun t=>Real.log (spectralTwoMass k n (a*t) (b*t)).re) 0

theorem finite_level_four_current_tensor {k:ℕ}(hk:0<k)(n:ℕ)(a b:ℝ):
    let z:=(partition k n 0).re
    let A:=(fullMassMoment k n 4 0 0 0).re/z
    let B:=(fullMassMoment k n 2 2 0 0).re/z
    let C:=(rayGrade k n 1 0 2 0).re/z
    connectedFourTensor k n a b=(a^4+b^4)*(A-3*C^2)+6*a^2*b^2*(B-C^2):=by
  dsimp only
  rw [connectedFourTensor,original_ray_connected_four hk,true_mass_fourth_rays,
    integrated_current_transposition k n 0 4 0 0,all_physical_quadratic_rays]
  have first (x y:ℝ)(p q:ℂ):(((x:ℂ)*p+(y:ℂ)*q).re)=x*p.re+y*q.re:=by simp [Complex.mul_re]
  have factors (x:ℝ)(z:ℂ):((x:ℂ)*z).re=x*z.re:=by simp [Complex.mul_re]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_add]
  push_cast
  norm_num [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.mul_re,Complex.add_re]
  <;>ring

/-- Connected diagonal unit-GNO four-point function. The mixed subtraction
is one rather than three axial squares, as required by the two independent
mass reflections. It is not set to zero by the quadratic current metric. -/
theorem unit_GNO_connected_four {k:ℕ}(hk:0<k)(n:ℕ):
    let z:=(partition k n 0).re
    let A:=(fullMassMoment k n 4 0 0 0).re/z
    let B:=(fullMassMoment k n 2 2 0 0).re/z
    let C:=(rayGrade k n 1 0 2 0).re/z
    connectedFourTensor k n (2/(k:ℝ)) (2/(k:ℝ))=
      (2/(k:ℝ))^4*(2*(A-3*C^2)+6*(B-C^2)):=by
  dsimp only;rw [finite_level_four_current_tensor hk];ring

#print axioms original_ray_connected_four
#print axioms unit_GNO_connected_four
end AdS4CFT3.MassGas.TwoSource
