import AdS4CFT3.DiskQESAngularNonradialGalerkinTrial
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity
import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm

/-!
# Concrete nonradial exact nonlinear Galerkin existence for the physical dipole trial
The actual physical height norm of the dipole profile
t³(1−t²)cos φ is 8π/693 in squared norm, obtained by
true physical Fubini integration and the actual angular
cos² mean. Hence its gradient vector is nonzero. The
actual scaled derivative bound of 65 gives the radius
‖u₀‖/sqrt(66), on which the exact convex-state Galerkin
existence and uniqueness theorem applies for sufficiently
small prescribed state force at vacuum. This is a
nonradial exact Galerkin residual, not a claim of
unrestricted nonradial QES existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem nonradial_galerkin_profile_square_integral :
    (∫t in Ioo (0:ℝ) 1,(t^3*(1-t^2))^2)=8/693 := by
  have E:(fun t:ℝ=>(t^3*(1-t^2))^2)=fun t=>t^6-2*t^8+t^10:=by funext t;ring
  rw [E,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have A:IntervalIntegrable (fun t:ℝ=>t^6) volume 0 1:=(continuous_id.pow 6).continuousOn.intervalIntegrable
  have B:IntervalIntegrable (fun t:ℝ=>2*t^8) volume 0 1:=((continuous_id.pow 8).continuousOn.intervalIntegrable).const_mul _
  have C:IntervalIntegrable (fun t:ℝ=>t^10) volume 0 1:=(continuous_id.pow 10).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_add (A.sub B) C,intervalIntegral.integral_sub A B,intervalIntegral.integral_const_mul]
  rw [integral_pow,integral_pow,integral_pow]
  norm_num

theorem nonradial_galerkin_trial_height_square_norm :
    ‖diskPhysicalHeightL2 nonradial_galerkin_trial_admissible‖^2=8*π/693 := by
  let H:=nonradial_galerkin_trial_admissible
  have I:= (physical_graph_height_memLp H).integrable_sq
  rw [←real_inner_self_eq_norm_sq]
  unfold diskPhysicalHeightL2
  rw [actual_L2_inner_real]
  change (∫x:ℝ×ℝ,nonradialGalerkinTrial x.1 x.2*nonradialGalerkinTrial x.1 x.2 ∂diskMeasure)=_
  rw [show (fun x:ℝ×ℝ=>nonradialGalerkinTrial x.1 x.2*nonradialGalerkinTrial x.1 x.2)=
    (fun x=>nonradialGalerkinTrial x.1 x.2 ^ 2) by funext x;ring]
  have K:Integrable (fun x:ℝ×ℝ=>nonradialGalerkinTrial x.1 x.2 ^ 2)
      (RadialChartMeasure.prod fullCircleVolume):=I
  change (∫x:ℝ×ℝ,nonradialGalerkinTrial x.1 x.2^2 ∂RadialChartMeasure.prod fullCircleVolume)=_
  rw [integral_prod _ K]
  have J:(∫φ:ℝ,cos φ^2 ∂fullCircleVolume)=π:=by
    unfold fullCircleVolume
    rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*π)]
    simpa only [Nat.cast_one,one_mul] using (cosine_square_mean (n:=1) (by norm_num))
  have E:(fun t:ℝ=>∫φ:ℝ,nonradialGalerkinTrial t φ^2 ∂fullCircleVolume)=
      fun t=>π*(t^3*(1-t^2))^2:=by
    funext t
    unfold nonradialGalerkinTrial
    simp only [mul_pow]
    rw [integral_const_mul,J]
    ring
  rw [E,integral_const_mul]
  change π*(∫t in Ioo (0:ℝ) 1,(t^3*(1-t^2))^2)=_
  rw [nonradial_galerkin_profile_square_integral]
  ring

def nonradialGalerkinDirection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    periodicPhysicalClosure H P :=
  ⟨diskEnergyVector nonradial_galerkin_trial_admissible,
    periodic_gradient_mem H P nonradial_galerkin_trial_admissible nonradial_galerkin_trial_periodic⟩

theorem nonradial_galerkin_direction_nonzero {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    nonradialGalerkinDirection H P≠0 := by
  intro E
  have A:=actual_physical_height_norm_bound nonradial_galerkin_trial_admissible
  have B:diskEnergyVector nonradial_galerkin_trial_admissible=0:=congrArg Subtype.val E
  rw [B,norm_zero] at A
  have C:=nonradial_galerkin_trial_height_square_norm
  have D:=le_antisymm A (norm_nonneg _)
  rw [D,zero_pow (by norm_num : (2:ℕ)≠0)] at C
  linarith only [C,pi_pos]

theorem nonradial_galerkin_concrete_radius {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    ∃r:ℝ,0<r ∧ PhysicalGalerkinScaledSlopeBall H P (Submodule.span ℝ {nonradialGalerkinDirection H P}) r :=
  actual_galerkin_physical_ray_positive_radius H P (nonradialGalerkinDirection H P)
    (nonradial_galerkin_direction_nonzero H P) (by norm_num : 0≤(65:ℝ)) nonradial_galerkin_trial_scaled_gradient_bound

theorem actual_nonradial_dipole_galerkin_qes_exists {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z)):
    let W:=Submodule.span ℝ {nonradialGalerkinDirection H P}
    ∃r:ℝ,0<r ∧ ∀eps:ℝ,0<eps → eps*‖Ψ 0‖<r/3 →
      ∃u:W,‖u‖<r ∧
      (∀v:W,inner ℝ (exactPeriodicQESResidual H P u.1 (Ψ (periodicHeightOperator H P u.1)) eps) v.1=0) ∧
      (∀w:W,actualExactWeakGeneralizedEntropy H P Q u.1 eps≤actualExactWeakGeneralizedEntropy H P Q w.1 eps) := by
  dsimp only
  let W:=Submodule.span ℝ {nonradialGalerkinDirection H P}
  obtain ⟨r,R,B⟩:=nonradial_galerkin_concrete_radius H P
  refine ⟨r,R,?_⟩
  intro eps E S
  obtain ⟨u,U,V,_,G⟩:=actual_exact_galerkin_exists_unique_minimum H P W Q QC C Ψ D E R B S
  exact ⟨u,U,V,G⟩

#print axioms nonradial_galerkin_trial_height_square_norm
#print axioms nonradial_galerkin_concrete_radius
#print axioms actual_nonradial_dipole_galerkin_qes_exists
end AdS4CFT3.DiskQES.Angular
