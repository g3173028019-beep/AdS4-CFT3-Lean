import AdS4CFT3.DiskQESAngularModeResolventEstimate
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Physical positive-mode Jacobi comparison without an artificial cutoff

The actual singular-endpoint disk Jacobi problem has positive
interior p and w and nonpositive endpoint comparison data.
A positive maximum is necessarily strictly interior; at it
the first derivative vanishes and the second derivative is
nonpositive. The physical Jacobi equation then forbids a
nonnegative sourced residual at a positive maximum. This
proves the closed-chart comparison principle for every
positive angular mode, including the exceptional dipole.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem local_max_second_derivative_nonpos {u : ℝ→ℝ} {t : ℝ}
    (H : IsLocalMax u t) (C : ContinuousAt u t):
    deriv (deriv u) t≤0 := by
  by_contra! N
  have M:=isLocalMin_of_deriv_deriv_pos N H.deriv_eq_zero C
  have E:u=ᶠ[𝓝 t] (fun _=>u t):=by
    filter_upwards [H,M] with x A B
    exact le_antisymm A B
  have Z:=E.deriv.deriv_eq
  simp at Z
  linarith only [Z,N]

theorem positive_mode_maximum_principle {n : ℕ} (N : 0<n) {f u : ℝ→ℝ}
    (S : MixedModeResponse n f u) (C : ContinuousOn u (Icc 0 1))
    (R : u 0≤0) (A : u 1≤0) (F : ∀t∈Ioo (0:ℝ) 1,0≤f t):
    ∀t∈Icc (0:ℝ) 1,u t≤0 := by
  intro t T
  by_contra! E
  obtain ⟨z,Z,M⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) C
  have U:0<u z:=E.trans_le (M T)
  have Z0:z≠0:=by intro K;subst z;linarith only [U,R]
  have Z1:z≠1:=by intro K;subst z;linarith only [U,A]
  have X:z∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne Z.1 Z0.symm,lt_of_le_of_ne Z.2 Z1⟩
  have L:IsLocalMax u z:=M.isLocalMax (mem_of_superset (Ioo_mem_nhds X.1 X.2) Ioo_subset_Icc_self)
  have D:=L.deriv_eq_zero
  have E2:=local_max_second_derivative_nonpos L (S.jets z X).1.continuousAt
  have H:=((jacobi_radial_weight_d X).fun_mul (S.jets z X).2.hasDerivAt).unique (S.equation z X)
  rw [D,mul_zero,zero_add] at H
  have P:0<radialWeight z:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight z:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have B:0<(n:ℝ)^2*angularWeight z*u z:=mul_pos (mul_pos (sq_pos_of_pos N0) W) U
  have Q0:=mul_nonpos_of_nonneg_of_nonpos P.le E2
  change radialWeight z*deriv (deriv u) z=(n:ℝ)^2*angularWeight z*u z+f z at H
  linarith only [H,B,Q0,F z X]

theorem actual_positive_response_endpoints {n : ℕ} (N : 0<n) (j : ℝ→ℝ):
    positiveLeadingResponse n j 0=0 ∧ positiveLeadingResponse n j 1=0 := by
  by_cases E:n=1
  · subst n;simpa [positiveLeadingResponse] using Dipole.dipole_response_endpoints j
  · have A:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
    simpa [positiveLeadingResponse,E] using response_endpoints A j

#print axioms local_max_second_derivative_nonpos
#print axioms positive_mode_maximum_principle
end AdS4CFT3.DiskQES.Angular
