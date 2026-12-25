import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Global physical nonlinear area-defect Lipschitz estimate
The actual measured square-root area density estimate,
together with physical L² product Cauchy-Schwarz, gives a
direct bound in the true complete Jacobi energy norm.
There is no small-graph expansion or auxiliary cutoff
assumption in this continuity estimate.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular

theorem weak_physical_area_norm_lipschitz (u v : DiskEnergyHilbert):
    |weakPhysicalAreaDefect u-weakPhysicalAreaDefect v|≤‖u-v‖*(‖u‖+‖v‖) := by
  have A:=weak_area_density_difference_integral u v
  have S:∀i:Fin 2,‖u i-v i‖≤‖u-v‖:=fun i=>PiLp.norm_apply_le (u-v) i
  have T:∀i:Fin 2,‖u i+v i‖≤‖u‖+‖v‖:=fun i=>
    (PiLp.norm_apply_le (u+v) i).trans (norm_add_le u v)
  have B:∀i:Fin 2,‖u i-v i‖*‖u i+v i‖≤‖u-v‖*(‖u‖+‖v‖):=fun i=>
    mul_le_mul (S i) (T i) (norm_nonneg _) (norm_nonneg _)
  linarith only [A,B 0,B 1]

#print axioms weak_physical_area_norm_lipschitz
end AdS4CFT3.DiskQES.Angular
