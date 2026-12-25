import AdS4CFT3.DiskQESNonradialCorrectedGraphResidual

/-!
# Exact small-amplitude physical current derivative, not merely cubic truncation
For a base physical current P(x) and actual nonnegative
base Gram excess K(x), the nonlinear current of the
amplitude-scaled graph is εP/sqrt(1+ε²K). Its true
coordinate derivative is exactly
εP'/root−ε³PK'/(2 root³).
After dividing the divergence by ε the manufactured
affine state source has its actual Jacobi force plus an
explicit exact nonlinear correction. This identity is
valid throughout the genuine physical chart.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_scaled_current_coordinate_derivative {P Q : ℝ→ℝ} {p q dp dq x : ℝ}
    (HP : HasDerivAt P dp x) (HQ : HasDerivAt Q dq x) (E0 : P x=p) (E1 : Q x=q) (N : 0≤q)
    (eps : ℝ):
    HasDerivAt (fun y=>eps*P y/sqrt (1+eps^2*Q y))
      (eps*dp/sqrt (1+eps^2*q)-eps^3*p*dq/(2*(sqrt (1+eps^2*q))^3)) x := by
  have D:0<1+eps^2*Q x:=by rw [E1];positivity
  have A:=HP.const_mul eps
  have B:=((HQ.const_mul (eps^2)).const_add 1).sqrt D.ne'
  apply (A.div B (sqrt_pos.mpr D).ne').congr_deriv
  rw [E0,E1]
  have R:0<sqrt (1+eps^2*q):=sqrt_pos.mpr (by positivity)
  field_simp [R.ne'] <;>ring

theorem scaled_physical_gram_root {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (r a eps : ℝ):
    gramRoot t (eps*r) (eps*a)=sqrt (1+eps^2*K t r a) := by
  unfold gramRoot K
  congr 1
  field_simp [(ang_pos T).ne'] <;>ring

theorem actual_scaled_graph_radial_momentum_derivative {h : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    HasDerivAt (fun x=>radialMomentum x (eps*graphRadial h x φ) (eps*graphAngular h x φ))
      (eps*deriv (fun x=>linearRadial h x φ) t/sqrt (1+eps^2*graphNorm h t φ)-
        eps^3*linearRadial h t φ*deriv (fun x=>graphNorm h x φ) t/(2*(sqrt (1+eps^2*graphNorm h t φ))^3)) t := by
  have E:=actual_scaled_current_coordinate_derivative
    (linear_radial_diff H T φ).hasDerivAt (graph_norm_radial_diff H T φ).hasDerivAt
    rfl rfl (K_nonneg T _ _) eps
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold radialMomentum linearRadial graphNorm
  rw [scaled_physical_gram_root X]
  ring

theorem actual_scaled_graph_angular_momentum_derivative {h : ℝ→ℝ→ℝ}
    (H : InteriorGraphJets h) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ eps : ℝ):
    HasDerivAt (fun y=>angularMomentum t (eps*graphRadial h t y) (eps*graphAngular h t y))
      (eps*deriv (linearAngular h t) φ/sqrt (1+eps^2*graphNorm h t φ)-
        eps^3*linearAngular h t φ*deriv (graphNorm h t) φ/(2*(sqrt (1+eps^2*graphNorm h t φ))^3)) φ := by
  have E:=actual_scaled_current_coordinate_derivative
    (linear_angular_diff H T φ).hasDerivAt (graph_norm_angular_diff H T φ).hasDerivAt
    rfl rfl (K_nonneg T _ _) eps
  apply E.congr_of_eventuallyEq
  exact Eventually.of_forall fun y=>by
    unfold angularMomentum linearAngular graphNorm
    change angularWeight t*(eps*graphAngular h t y)/gramRoot t (eps*graphRadial h t y) (eps*graphAngular h t y)=_
    rw [scaled_physical_gram_root T]
    ring

#print axioms actual_scaled_graph_radial_momentum_derivative
#print axioms actual_scaled_graph_angular_momentum_derivative
end AdS4CFT3.DiskQES.Angular
