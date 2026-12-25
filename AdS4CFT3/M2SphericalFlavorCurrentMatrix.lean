import AdS4CFT3.M2AllLevelMassResponseMetric
import AdS4CFT3.M2UnitGNOCurrentLimitCore
/-! # The boundary current matrix for arbitrary physical mass generators
A and B are independently normalized real masses in the original ABJM
integral. Give two source generators by their actual displacements in
these coordinates. Polarized Ward response recovers the full symmetric
two-current coefficient; an orthogonal pair has exactly zero mixing at
each finite rank, not just a leading cancellation. Only the asymptotic
of the single axial Hessian enters the rate, and standard Ward input is
explicit when identifying an intrinsic position-space CFT coefficient. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Real Filter

def generatorPair (v w:ℝ×ℝ):ℝ:=v.1*w.1+v.2*w.2
def sphereFlavorTau (k n:ℕ)(v w:ℝ×ℝ):ℝ:=2/π^2*currentBilinear k n v.1 v.2 w.1 w.2
def unitTopGenerator (k:ℕ):ℝ×ℝ:=(2/(k:ℝ),2/(k:ℝ))

theorem both_generated_currents {k:ℕ}(hk:0<k)(n:ℕ)(v w:ℝ×ℝ):
    sphereFlavorTau k n v w=(2/π^2*generatorPair v w)*deriv (deriv (singleMassFree k n)) 0:=by
  rw [sphereFlavorTau,measured_flavor_metric hk n (M2AllRankOrdered.original_zero_mass_strictly_positive hk n).ne']
  unfold generatorPair;ring

theorem physical_Hopf_is_the_diagonal {k:ℕ}(hk:0<k)(n:ℕ):
    sphereFlavorTau k n (unitTopGenerator k) (unitTopGenerator k)=localizedTauTop k n:=by
  rw [both_generated_currents hk,localizedTauTop,unconditional_finite_Hopf_Hessian hk]
  unfold unitTopGenerator generatorPair;ring

theorem no_mixing_at_any_rank {k:ℕ}(hk:0<k)(n:ℕ){v w:ℝ×ℝ}(orth:generatorPair v w=0):
    sphereFlavorTau k n v w=0:=by rw [both_generated_currents hk,orth,mul_zero,zero_mul]

theorem common_and_relative_currents_do_not_mix {k:ℕ}(hk:0<k)(n:ℕ)(q:ℝ):
    sphereFlavorTau k n (unitTopGenerator k) (q,-q)=0:=by
  apply no_mixing_at_any_rank hk;unfold unitTopGenerator generatorPair;ring

theorem full_flavor_tau_limit_of_axial {k:ℕ}(hk:0<k)(s:axialHessianRate k)(v w:ℝ×ℝ):
    Tendsto (fun n:ℕ=>sphereFlavorTau k n v w/((n:ℝ)*sqrt n)) atTop
      (𝓝 (2*sqrt (2*(k:ℝ))/(3*π)*generatorPair v w)):=by
  have H:=s.const_mul (2/π^2*generatorPair v w)
  have C:(2/π^2*generatorPair v w)*(π/3*sqrt (2*(k:ℝ)))=
      2*sqrt (2*(k:ℝ))/(3*π)*generatorPair v w:=by field_simp [pi_pos.ne'] <;>ring
  rw [C] at H;apply H.congr;intro n;rw [both_generated_currents hk];ring

theorem all_physical_flavor_two_points {k:ℕ}(hk:0<k)(s:axialHessianRate k)(v w:ℝ×ℝ)(C:ℕ→ℝ)
    (ward:∀n,4*π^2*C n=sphereFlavorTau k n v w):
    Tendsto (fun n:ℕ=>C n/((n:ℝ)*sqrt n)) atTop
      (𝓝 (sqrt (2*(k:ℝ))/(6*π^3)*generatorPair v w)):=by
  have H:=(full_flavor_tau_limit_of_axial hk s v w).div_const (4*π^2)
  have c:2*sqrt (2*(k:ℝ))/(3*π)*generatorPair v w/(4*π^2)=
      sqrt (2*(k:ℝ))/(6*π^3)*generatorPair v w:=by field_simp [pi_pos.ne'] <;>ring
  rw [c] at H;apply H.congr;intro n;rw [←ward];field_simp [pi_pos.ne'] <;>ring

#print axioms physical_Hopf_is_the_diagonal
#print axioms full_flavor_tau_limit_of_axial
end AdS4CFT3.MassGas.TwoSource
