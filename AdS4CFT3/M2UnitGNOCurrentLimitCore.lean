import AdS4CFT3.M2TopologicalFICommonHessian
import AdS4CFT3.M2SphereTorusSupport
/-! # The boundary Hopf Ward coefficient using just the one-mass LDP endpoint
All finite-rank local positivity, real differentiability, normalization
of the unit GNO charge and exact original Abel limit are now discharged
by the direct finite-level files. The only remaining input in this core
is the known one-mass *derivative* asymptotic, isolated so that the
large historical spectral proof need not be rebuilt alongside the FI
derivation. No metric, Newton constant or bulk flux appears here. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter

def axialHessianRate (k:ℕ):Prop:=
  Tendsto (fun n:ℕ=>deriv (deriv (singleMassFree k n)) 0/((n:ℝ)*sqrt n)) atTop
    (𝓝 (π/3*sqrt (2*(k:ℝ))))

theorem unconditional_finite_Hopf_Hessian {k:ℕ}(hk:0<k)(n:ℕ):
    deriv (deriv (sphereUnitTopFree k n)) 0=
      8/(k:ℝ)^2*deriv (deriv (singleMassFree k n)) 0:=
  canonical_topological_hessian hk n (M2AllRankOrdered.original_zero_mass_strictly_positive hk n).ne'

theorem all_level_topological_tau_of_axial {k:ℕ}(hk:0<k)(s:axialHessianRate k):
    Tendsto (fun n:ℕ=>localizedTauTop k n/((n:ℝ)*sqrt n)) atTop
      (𝓝 (16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2))):=
  topological_tau_of_rate hk (fun n=>(M2AllRankOrdered.original_zero_mass_strictly_positive hk n).ne') s

theorem all_level_position_current_of_axial {k:ℕ}(hk:0<k)(s:axialHessianRate k):
    Tendsto (fun n:ℕ=>(localizedTauTop k n/(4*π^2))/((n:ℝ)*sqrt n)) atTop
      (𝓝 (4*sqrt (2*(k:ℝ))/(3*π^3*(k:ℝ)^2))) :=by
  have H:=(all_level_topological_tau_of_axial hk s).div_const (4*π^2)
  have val:16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2)/(4*π^2)=
      4*sqrt (2*(k:ℝ))/(3*π^3*(k:ℝ)^2):=by
    field_simp [pi_pos.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;>ring
  rw [val] at H;apply H.congr;intro n;ring

theorem all_level_intrinsic_current_of_axial {k:ℕ}(hk:0<k)(s:axialHessianRate k)(CJ:ℕ→ℝ)
    (W:∀n,4*π^2*CJ n=localizedTauTop k n):
    Tendsto (fun n:ℕ=>CJ n/((n:ℝ)*sqrt n)) atTop
      (𝓝 (4*sqrt (2*(k:ℝ))/(3*π^3*(k:ℝ)^2))) :=by
  apply (all_level_position_current_of_axial hk s).congr;intro n
  rw [←W];field_simp [pi_pos.ne'] <;>ring

#print axioms unconditional_finite_Hopf_Hessian
#print axioms all_level_position_current_of_axial
end AdS4CFT3.MassGas.TwoSource
