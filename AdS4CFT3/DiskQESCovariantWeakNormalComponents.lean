import AdS4CFT3.DiskQESCovariantMeasuredL2Multiplier
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightOperator

/-! # True completed periodic two-normal Hilbert components

A coupled infinitesimal normal direction is a genuine pair
of completed physical periodic spatial/temporal gradients.
The five measured variables entering the exact Lorentzian
Jacobi Hessian are the actual reconstructed spatial height
and the four weighted physical gradient L² components.
Each is a continuous linear map on this actual complete
two-normal Hilbert product; the physical height estimate
retains its true energy norm control.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

abbrev WeakNormalHilbert {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h):=
  PiLp 2 (fun _:Fin 2=>periodicPhysicalClosure H P)

def weakNormalGradientProjection {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (i j:Fin 2):WeakNormalHilbert H P→L[ℝ] DiskGradientL2 :=
  (PiLp.proj (p:=2) (β:=fun _:Fin 2=>DiskGradientL2) j).comp
    ((periodicPhysicalClosure H P).subtypeL.comp
      (PiLp.proj (p:=2) (β:=fun _:Fin 2=>periodicPhysicalClosure H P) i))

def weakNormalHeightProjection {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h):
    WeakNormalHilbert H P→L[ℝ] DiskGradientL2 :=
  (periodicHeightOperator H P).comp
    (PiLp.proj (p:=2) (β:=fun _:Fin 2=>periodicPhysicalClosure H P) 0)

def weakNormalComponent {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h) (i:Fin 5):
    WeakNormalHilbert H P→L[ℝ] DiskGradientL2 :=
  if i=0 then weakNormalHeightProjection H P
  else if i=1 then weakNormalGradientProjection H P 0 0
  else if i=2 then weakNormalGradientProjection H P 0 1
  else if i=3 then weakNormalGradientProjection H P 1 0
  else weakNormalGradientProjection H P 1 1

theorem weak_normal_component_zero {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    weakNormalComponent H P 0 u=periodicHeightOperator H P (u 0):=by rfl

theorem weak_normal_component_one {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    weakNormalComponent H P 1 u=(u 0).1 0:=by rfl

theorem weak_normal_component_two {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    weakNormalComponent H P 2 u=(u 0).1 1:=by rfl

theorem weak_normal_component_three {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    weakNormalComponent H P 3 u=(u 1).1 0:=by rfl

theorem weak_normal_component_four {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    weakNormalComponent H P 4 u=(u 1).1 1:=by rfl

theorem weak_normal_spatial_component_norm_sq {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    ‖weakNormalComponent H P 1 u‖^2+‖weakNormalComponent H P 2 u‖^2=‖u 0‖^2:=by
  rw [weak_normal_component_one,weak_normal_component_two]
  change ‖(u 0).1 0‖^2+‖(u 0).1 1‖^2=‖(u 0).1‖^2
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]

theorem weak_normal_temporal_component_norm_sq {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):
    ‖weakNormalComponent H P 3 u‖^2+‖weakNormalComponent H P 4 u‖^2=‖u 1‖^2:=by
  rw [weak_normal_component_three,weak_normal_component_four]
  change ‖(u 1).1 0‖^2+‖(u 1).1 1‖^2=‖(u 1).1‖^2
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]

theorem weak_normal_height_component_norm {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P):‖weakNormalComponent H P 0 u‖≤‖u 0‖:=by
  rw [weak_normal_component_zero]
  exact periodic_height_operator_norm_bound H P (u 0)

def weakNormalPointJet {h:ℝ→ℝ→ℝ} (H:PhysicalFiniteGraph h) (P:CirclePeriodicGraph h)
    (u:WeakNormalHilbert H P) (x:ℝ×ℝ):Fin 5→ℝ :=
  fun i=>weakNormalComponent H P i u x

#print axioms weak_normal_spatial_component_norm_sq
#print axioms weak_normal_height_component_norm
end AdS4CFT3.DiskQES.Covariant
