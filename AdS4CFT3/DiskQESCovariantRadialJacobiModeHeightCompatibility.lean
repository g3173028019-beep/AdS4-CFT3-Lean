import AdS4CFT3.DiskQESCovariantRadialJacobiMomentFlux
import AdS4CFT3.DiskQESAngularStateForceLocalWeakSystem

/-! # Actual two-normal Fourier height compatibility

The projected measured weighted radial and angular
components belong to the same actual reconstructed physical
heights. Apply the existing real complete-period weak
height differentiation relations to each normal separately.
The cosine height moments have true scalar weak radial
derivatives locally; their sine weighted angular moments
are exactly minus the frequency times the respective
actual height moments with the physical angular weight.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.jacobiHeightMoment {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ):ℝ→ℝ :=
  weakPointwiseCosMoment (S.normalHeightPair u i) q β

def SmallActualCovariantRadialSolution.jacobiHeightRadialMoment {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ):ℝ→ℝ :=
  weakPointwiseCosMoment (weakUnweightedR (u i).1) q β

theorem SmallActualCovariantRadialSolution.jacobi_height_moment_local_weak_derivative {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    ScalarWeakDerivativeOn r s (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β):=
  actual_local_weak_height_mode_system S.finite_graphs.1
    (periodic_gradient_closure_le S.finite_graphs.1 S.finite_graphs.2.2.1 (u i).2) q β R RS T

theorem SmallActualCovariantRadialSolution.jacobi_height_moment_angular_compatibility {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),
      weakPointwiseSinMoment ((u i).1 1) q β t=
        sqrt (angularWeight t)*(-(q:ℝ)*S.jacobiHeightMoment u i q β t):=by
  have E:=actual_periodic_angular_moment_ae S.finite_graphs.1 S.finite_graphs.2.2.1 (u i).2 q β
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,E] with t T H
  change weakPointwiseSinMoment (weakUnweightedA (u i).1) q β t= -(q:ℝ)*S.jacobiHeightMoment u i q β t at H
  rw [weighted_angular_sin_moment_eq (u i).1 q β t T,H]

theorem SmallActualCovariantRadialSolution.jacobi_cos_moments_physical_components {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ)
    (T:t∈Ioo (0:ℝ) 1):
    S.weakJacobiCosMoments u q β t 0=S.jacobiHeightMoment u 0 q β t ∧
    S.weakJacobiCosMoments u q β t 1=sqrt (radialWeight t)*S.jacobiHeightRadialMoment u 0 q β t ∧
    S.weakJacobiCosMoments u q β t 3=sqrt (radialWeight t)*S.jacobiHeightRadialMoment u 1 q β t := by
  refine ⟨?_,?_,?_⟩
  · unfold SmallActualCovariantRadialSolution.weakJacobiCosMoments SmallActualCovariantRadialSolution.jacobiHeightMoment
      SmallActualCovariantRadialSolution.jacobiComponent
    rw [weak_normal_component_zero,S.normal_height_pair_component]
  · unfold SmallActualCovariantRadialSolution.weakJacobiCosMoments SmallActualCovariantRadialSolution.jacobiHeightRadialMoment
      SmallActualCovariantRadialSolution.jacobiComponent
    rw [weak_normal_component_one,weighted_radial_cos_moment_eq (u 0).1 q β t T]
  · unfold SmallActualCovariantRadialSolution.weakJacobiCosMoments SmallActualCovariantRadialSolution.jacobiHeightRadialMoment
      SmallActualCovariantRadialSolution.jacobiComponent
    rw [weak_normal_component_three,weighted_radial_cos_moment_eq (u 1).1 q β t T]

theorem SmallActualCovariantRadialSolution.jacobi_sin_moments_physical_components {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ):
    ∀ᵐt ∂volume.restrict (Ioo (0:ℝ) 1),
      S.weakJacobiSinMoments u q β t 2=sqrt (angularWeight t)*(-(q:ℝ)*S.jacobiHeightMoment u 0 q β t) ∧
      S.weakJacobiSinMoments u q β t 4=sqrt (angularWeight t)*(-(q:ℝ)*S.jacobiHeightMoment u 1 q β t):=by
  filter_upwards [S.jacobi_height_moment_angular_compatibility u 0 q β,
    S.jacobi_height_moment_angular_compatibility u 1 q β] with t A B
  unfold SmallActualCovariantRadialSolution.weakJacobiSinMoments SmallActualCovariantRadialSolution.jacobiComponent
  rw [weak_normal_component_two,weak_normal_component_four]
  exact ⟨A,B⟩

theorem SmallActualCovariantRadialSolution.jacobi_height_moment_local_primitive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    ∃c:ℝ,∀ᵐt ∂volume.restrict (Ioo r s),
      S.jacobiHeightMoment u i q β t=c+∫x in r..t,S.jacobiHeightRadialMoment u i q β x:=
  scalar_weak_primitive_absolutelyContinuousOn RS (S.jacobi_height_moment_local_weak_derivative u i q β R RS T)

#print axioms SmallActualCovariantRadialSolution.jacobi_height_moment_local_primitive
#print axioms SmallActualCovariantRadialSolution.jacobi_sin_moments_physical_components
end AdS4CFT3.DiskQES.Covariant
