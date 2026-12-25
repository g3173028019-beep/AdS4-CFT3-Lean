import AdS4CFT3.DiskQESAngularScaledSlopeClosedLimit
import AdS4CFT3.DiskQESAngularExactWeakAreaLocalEllipticity

/-!
# Conditional nonradial full QES limit retains actual finite-slope ellipticity
When the same prescribed convex state admits nested dense
actual Galerkin solutions with a uniform physical scaled
slope bound, their strong full weak QES limit satisfies
the exact residual on every physical direction and
retains the AE slope bound. Therefore its actual exact
area second variation is uniformly positive against
all complete physical gradient directions. This is a
precise bridge from a demonstrated uniform nonlinear
Galerkin slope estimate to the local elliptic regime
of the full nonradial weak surface. The existence of
such a uniform estimate is still a substantive premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_nested_galerkin_full_qes_finite_slope {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (Q : DiskGradientL2→ℝ) (QC : Continuous Q) (C : ConvexOn ℝ univ Q)
    (Ψ : DiskGradientL2→DiskGradientL2) (D : ∀z,StateDirectionalForceAt Q z (Ψ z))
    {eps : ℝ} (E : 0<eps)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P)) (M : Monotone W)
    (W0 : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    (u : ℕ→periodicPhysicalClosure H P) (U : ∀n,u n∈W n)
    (B : ∀n,∀ᵐx ∂diskMeasure,x.1^2*((u n).1 0 x^2+(u n).1 1 x^2)≤1)
    (S : ∀n,∀v∈W n,inner ℝ (exactPeriodicQESResidual H P (u n) (Ψ (periodicHeightOperator H P (u n))) eps) v=0):
    ∃v:periodicPhysicalClosure H P,Tendsto u atTop (𝓝 v) ∧
      exactPeriodicQESResidual H P v (Ψ (periodicHeightOperator H P v)) eps=0 ∧
      (∀w:periodicPhysicalClosure H P,actualExactWeakGeneralizedEntropy H P Q v eps≤actualExactWeakGeneralizedEntropy H P Q w eps) ∧
      (∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1) ∧
      ∀w:periodicPhysicalClosure H P,‖w‖^2/3≤actualWeakAreaSecondVariation v.1 w.1 := by
  obtain ⟨v,L,R,G⟩:=actual_nested_galerkin_dense_full_qes H P Q QC C Ψ D E W M W0 u U B S
  have L0:Tendsto (fun n=>(u n).1) atTop (𝓝 v.1):=continuous_subtype_val.continuousAt.tendsto.comp L
  have V:=actual_scaled_slope_bound_strong_limit L0 B
  refine ⟨v,L,R,G,V,?_⟩
  intro w
  exact actual_weak_area_local_hessian_ellipticity w.1 V

#print axioms actual_nested_galerkin_full_qes_finite_slope
end AdS4CFT3.DiskQES.Angular
