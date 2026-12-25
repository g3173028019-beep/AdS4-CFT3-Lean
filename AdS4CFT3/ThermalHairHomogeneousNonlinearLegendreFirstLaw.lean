import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! # Actual nonlinear Helmholtz and mixed-source Legendre differentials

For a differentiable family of physical states obeying the genuine
mixed-energy first law dE=T dS+N j dα, ordinary product
differentiation gives dF=−S dT+N j dα and the independent-source
Legendre potential G=E−TS−N j α obeys dG=−S dT−N α dj.
The mixed source sign is therefore fixed by the real BF source work.
The result is local on a differentiable nonlinear family; it does not
claim global existence or uniqueness of the thermal ensemble.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def physicalHelmholtzEnergy (E T S:ℝ→ℝ) (s:ℝ):ℝ:=E s-T s*S s
def physicalMixedGibbsEnergy (N:ℝ) (E T S j α:ℝ→ℝ) (s:ℝ):ℝ:=
  physicalHelmholtzEnergy E T S s-N*j s*α s

theorem physical_helmholtz_path_first_law
    {E T S j:ℝ→ℝ} {s N dT dS dα:ℝ}
    (HE:HasDerivAt E (T s*dS+N*j s*dα) s)
    (HT:HasDerivAt T dT s) (HS:HasDerivAt S dS s):
    HasDerivAt (physicalHelmholtzEnergy E T S) (-(S s)*dT+N*j s*dα) s:=by
  apply (HE.fun_sub (HT.fun_mul HS)).congr_deriv
  ring

theorem physical_mixed_Gibbs_path_first_law
    {E T S j α:ℝ→ℝ} {s N dT dS dj dα:ℝ}
    (HE:HasDerivAt E (T s*dS+N*j s*dα) s)
    (HT:HasDerivAt T dT s) (HS:HasDerivAt S dS s)
    (HJ:HasDerivAt j dj s) (HA:HasDerivAt α dα s):
    HasDerivAt (physicalMixedGibbsEnergy N E T S j α)
      (-(S s)*dT-N*α s*dj) s:=by
  apply ((physical_helmholtz_path_first_law HE HT HS).fun_sub ((HJ.const_mul N).fun_mul HA)).congr_deriv
  ring

theorem physical_helmholtz_fixed_mixed_source
    {E T S j:ℝ→ℝ} {s N dT dS dα:ℝ} (j0:j s=0)
    (HE:HasDerivAt E (T s*dS+N*j s*dα) s)
    (HT:HasDerivAt T dT s) (HS:HasDerivAt S dS s):
    HasDerivAt (physicalHelmholtzEnergy E T S) (-(S s)*dT) s:=by
  simpa only [j0,mul_zero,zero_mul,add_zero] using physical_helmholtz_path_first_law HE HT HS

theorem physical_Gibbs_fixed_source_temperature_derivative
    {E T S j α:ℝ→ℝ} {s N dS dα:ℝ}
    (HE:HasDerivAt E (T s*dS+N*j s*dα) s)
    (HT:HasDerivAt T 1 s) (HS:HasDerivAt S dS s)
    (HJ:HasDerivAt j 0 s) (HA:HasDerivAt α dα s):
    HasDerivAt (physicalMixedGibbsEnergy N E T S j α) (-(S s)) s:=by
  simpa only [mul_one,mul_zero,sub_zero] using physical_mixed_Gibbs_path_first_law HE HT HS HJ HA

theorem physical_Gibbs_fixed_temperature_source_derivative
    {E T S j α:ℝ→ℝ} {s N dS dα:ℝ}
    (HE:HasDerivAt E (T s*dS+N*j s*dα) s)
    (HT:HasDerivAt T 0 s) (HS:HasDerivAt S dS s)
    (HJ:HasDerivAt j 1 s) (HA:HasDerivAt α dα s):
    HasDerivAt (physicalMixedGibbsEnergy N E T S j α) (-(N*α s)) s:=by
  simpa only [mul_one,mul_zero,zero_sub] using physical_mixed_Gibbs_path_first_law HE HT HS HJ HA

#print axioms physical_mixed_Gibbs_path_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
