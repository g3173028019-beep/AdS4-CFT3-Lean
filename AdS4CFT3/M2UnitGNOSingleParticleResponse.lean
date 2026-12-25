import AdS4CFT3.M2UnitGNOFiniteObservables
/-! # A single mobile M2: the exact finite-level FI susceptibility
The two original bifundamental masses coincide only *after* the continuum
Abel limit. The resulting physical S³ partition is a squared sech.
Consequently the FI response is nonlinear at large source, but at
zero source its operational Ward coefficient is 4/k². This is a finite-N
calibration, not the asymptotic Hopf Maxwell normalization. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter

def topSlope (k:ℕ)(u:ℝ):ℝ:=2*(π/k)*sinh (π/k*u)/cosh (π/k*u)
def topCurvature (k:ℕ)(u:ℝ):ℝ:=2*(π/k)^2/cosh (π/k*u)^2

theorem unit_GNO_one_particle_partition {k:ℕ}(hk:0<k)(u:ℝ):
    spectralTwoMass k 1 ((2/(k:ℝ))*u) ((2/(k:ℝ))*u)=
      ((4*(k:ℝ)*cosh ((π/k)*u)^2:ℝ):ℂ)⁻¹:=by
  rw [exact_one_M2_two_mass hk,show π*((2/(k:ℝ))*u)/2=π/k*u by ring]
  congr 2;ring

theorem canonical_one_M2_free {k:ℕ}(hk:0<k)(u:ℝ):
    sphereUnitTopFree k 1 u=log (4*(k:ℝ))+2*log (cosh (π/k*u)):=by
  have h:0<(k:ℝ):=by exact_mod_cast hk
  rw [sphereUnitTopFree,unit_GNO_one_particle_partition hk,←Complex.ofReal_inv,Complex.ofReal_re,
    log_inv,neg_neg,log_mul (by positivity) (pow_ne_zero 2 (cosh_pos _).ne'),log_pow]
  push_cast;rfl

theorem true_unit_GNO_force {k:ℕ}(hk:0<k)(u:ℝ):
    HasDerivAt (sphereUnitTopFree k 1) (topSlope k u) u:=by
  let a:=π/(k:ℝ)
  have da:=((hasDerivAt_id' u).const_mul a)
  have logder:=(((hasDerivAt_cosh (a*u)).comp u da).log (cosh_pos _).ne').const_mul 2
  have D:HasDerivAt (fun t:ℝ=>log (4*(k:ℝ))+2*log (cosh (a*t))) (topSlope k u) u:=by
    apply ((hasDerivAt_const u (log (4*(k:ℝ)))).fun_add logder).congr_deriv
    simp only [topSlope,Function.comp_apply,a];ring
  rw [show sphereUnitTopFree k 1=(fun t=>log (4*(k:ℝ))+2*log (cosh (a*t))) from funext (canonical_one_M2_free hk)]
  exact D

theorem finite_source_response (k:ℕ)(u:ℝ):HasDerivAt (topSlope k) (topCurvature k u) u:=by
  let a:=π/(k:ℝ)
  have da:=((hasDerivAt_id' u).const_mul a)
  have s:=(hasDerivAt_sinh (a*u)).comp u da
  have c:=(hasDerivAt_cosh (a*u)).comp u da
  apply (((s.const_mul (2*a)).fun_div c (cosh_pos _).ne')).congr_deriv
  change (((2*a)*(cosh (a*u)*(a*1)))*cosh (a*u)-((2*a)*sinh (a*u))*(sinh (a*u)*(a*1)))/cosh (a*u)^2=2*a^2/cosh (a*u)^2
  congr 1;linear_combination 2*a^2*(cosh_sq_sub_sinh_sq (a*u))

theorem one_GNO_hessian {k:ℕ}(hk:0<k)(u:ℝ):
    deriv (deriv (sphereUnitTopFree k 1)) u=topCurvature k u:=by
  rw [show deriv (sphereUnitTopFree k 1)=topSlope k from funext (fun t=>(true_unit_GNO_force hk t).deriv)]
  exact (finite_source_response k u).deriv

theorem unit_GNO_rank_one_ward {k:ℕ}(hk:0<k):localizedTauTop k 1=4/(k:ℝ)^2:=by
  simp only [localizedTauTop,one_GNO_hessian hk,topCurvature,mul_zero,cosh_zero,one_pow,div_one]
  field_simp [pi_pos.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;>ring

theorem one_particle_real_FI_positivity {k:ℕ}(hk:0<k)(u:ℝ):
    0<deriv (deriv (sphereUnitTopFree k 1)) u:=by
  have h:0<(k:ℝ):=by exact_mod_cast hk
  rw [one_GNO_hessian hk,topCurvature];positivity

#print axioms unit_GNO_one_particle_partition
#print axioms unit_GNO_rank_one_ward
end AdS4CFT3.MassGas.TwoSource
