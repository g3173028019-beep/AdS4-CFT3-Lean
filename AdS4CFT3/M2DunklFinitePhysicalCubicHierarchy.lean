import AdS4CFT3.M2DunklFiniteReducedPeriodRows
import AdS4CFT3.M2DunklFiniteCubicPeriod
/-! # The finite-rank nonlinear cubic M2 Ward hierarchy, all d≥3
In ε₁=1 units, d=m+3, σ₂=1+c+c² and σ₃=−c(1+c).
The commutator of the true cubic momentum and the pure trace p_d is
3d times the actual Weyl-ordered two-momentum insertion, plus the
single- and double-trace contacts of Gaiotto–Abajian (2.11). The
proof is internal to the type-A spherical polynomial model; it
does not establish a new equivalence of QFTs or of sphere states. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

def physicalNonlinear (N:ℕ)(c:ℂ)(m:ℕ):Wave N:=
  (sigmaTwo c*(((m:ℂ)+3)*(m+2)*(m+1))/4) • powerSum N m+
  ((3/2:ℂ)*sigmaThree c) • finalDouble N m

theorem arbitrary_degree_cubic_residual (c:ℂ)(m:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    hierarchyResidual c (m+2) P=physicalNonlinear N c m*P:=by
  have nz:(m:ℂ)+4≠0:=by exact_mod_cast (show m+4≠0 by omega)
  suffices eq:((m:ℂ)+4) • hierarchyResidual c (m+2) P=
      ((m:ℂ)+4) • (physicalNonlinear N c m*P) by
    have clear:=congrArg (fun X:Wave N=>((m:ℂ)+4)⁻¹ • X) eq
    simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using clear
  rw [measured_scalar_functional _ _ _ sym,functional_channel_decomposition,single_functional,
    complete_pair_transfer,complete_triple_transfer,smul_zero,add_zero]
  simp only [physicalNonlinear,sigmaTwo,sigmaThree,add_mul,sub_mul,smul_mul_assoc,
    smul_add,smul_sub,smul_smul,Nat.cast_add,Nat.cast_ofNat]
  module

/-- Entire pure-current generating family of the first nonlinear
Ward relation, for all finite N (including rank one), no regularity
of a color configuration and no choice of a polynomial vacuum. -/
theorem actual_full_nonlinear_cubic_ward (c:ℂ)(m:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    bracket (traceMomentum N c 3) (tracePosition N (m+3)) P=
      (3*((m:ℂ)+3)) • trueTwoMomentum c (m+2) P+physicalNonlinear N c m*P:=by
  have e:=arbitrary_degree_cubic_residual c m P sym
  change bracket (traceMomentum N c 3) (tracePosition N (m+3)) P-
    3*C ((m+3:ℕ):ℂ)*trueTwoMomentum c (m+2) P=physicalNonlinear N c m*P at e
  have coeff:C (3*((m:ℂ)+3))=3*(C ((m+3:ℕ):ℂ):Wave N):=by
    simp only [map_mul,map_ofNat,Nat.cast_add,Nat.cast_ofNat]
  rw [scalar_as_constant,coeff];linear_combination e

/-- The coefficient multiplying the double-trace sum is invariant
under the two indistinguishable period choices of this normalization. -/
theorem physical_contact_period_reflection (c:ℂ)(m:ℕ):
    physicalNonlinear N (-1-c) m=physicalNonlinear N c m:=by
  rw [physicalNonlinear,physicalNonlinear,(period_reflection c).1,(period_reflection c).2]

#print axioms arbitrary_degree_cubic_residual
#print axioms actual_full_nonlinear_cubic_ward
end AdS4CFT3.M2DunklFinite
