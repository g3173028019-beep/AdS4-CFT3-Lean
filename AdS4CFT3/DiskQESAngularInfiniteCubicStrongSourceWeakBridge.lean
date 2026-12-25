import AdS4CFT3.DiskQESAngularInfiniteCubicGreenMeasure
import AdS4CFT3.DiskQESAngularPeriodicWeakCubicPhysicalPDE

/-!
# True strong cubic source in the physical weak shape equation

For every actual periodic finite-energy test with compact
radial support, the exact cubic-current integration by
parts turns the nonlinear gradient work into minus the
actual continuous source divergence paired with the test
height. This gives the familiar inhomogeneous linear
Jacobi equation for the true completed cubic correction
as a distribution equation on the open physical chart.
Strong pointwise regularity of the weak solution itself
would still require a further elliptic regularity step.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def infiniteCubicStrongSource (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (x : ℝ×ℝ) :=
  infiniteCubicSourceR n α j x.1 x.2+infiniteCubicSourceA n α j x.1 x.2

theorem infinite_compact_cubic_radial_green_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (E0 : ∀φ,g r φ=0) (E1 : ∀φ,g s φ=0):
    (∫x,infiniteCubicRadialGreenDensity n α j g x.1 x.2 ∂compactGreenMeasure r s)=0 := by
  have I:Integrable (fun x=>infiniteCubicRadialGreenDensity n α j g x.1 x.2) (compactGreenMeasure r s):=
    (infinite_compact_cubic_green_integrability H α O G R RS S).1
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod_symm _ I]
  have K:(fun φ=>∫t in Ioc r s,infiniteCubicRadialGreenDensity n α j g t φ)=fun _=>0:=by
    funext φ
    rw [←intervalIntegral.integral_of_le RS.le,infinite_compact_cubic_radial_green_slice H.smooth α G R RS S,
      E0,E1,mul_zero,mul_zero,sub_self]
  rw [K];simp

theorem infinite_compact_cubic_angular_green_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    (∫x,infiniteCubicAngularGreenDensity n α j g x.1 x.2 ∂compactGreenMeasure r s)=0 := by
  have I:Integrable (fun x=>infiniteCubicAngularGreenDensity n α j g x.1 x.2) (compactGreenMeasure r s):=
    (infinite_compact_cubic_green_integrability H α O G R RS S).2
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod _ I]
  have K:(fun t=>∫φ in Ioc (0:ℝ) (2*π),infiniteCubicAngularGreenDensity n α j g t φ)=ᵐ[volume.restrict (Ioc r s)] fun _=>0:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact infinite_compact_cubic_angular_green_slice H.smooth α G P ⟨R.trans T.1,T.2.trans_lt S⟩
  rw [integral_congr_ae K];simp

theorem infinite_compact_cubic_source_green {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (E0 : ∀φ,g r φ=0) (E1 : ∀φ,g s φ=0):
    let h:=infiniteClosedGraph n α j
    (∫x,infiniteCubicStrongSource n α j x*measuredGraphHeight g x ∂compactGreenMeasure r s)+
      (∫x,cubicGraphWeakDensity h g x ∂compactGreenMeasure r s)=0 := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have Q:=infinite_closed_graph_physical H.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have D:=cubic_weak_work_integrable Q G B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have J:=D.mono_measure (compact_green_measure_le R S)
  let t:=(s+1)/2
  have ST:s<t:=by dsimp [t];linarith only [S]
  have T:t<1:=by dsimp [t];linarith only [S]
  have C0:=actual_infinite_cubic_divergence_continuous_on_strip H.smooth α R RS.le ST T
  have B0:Icc r s ×ˢ Icc (0:ℝ) (2*π)⊆Icc r s ×ˢ univ:=fun x X=>⟨X.1,mem_univ _⟩
  have I:=compact_continuous_times_physical_height R S (C0.mono B0) G
  change (∫x,(infiniteCubicSourceR n α j x.1 x.2+infiniteCubicSourceA n α j x.1 x.2)*g x.1 x.2 ∂compactGreenMeasure r s)+
    (∫x,cubicGraphWeakDensity h g x ∂compactGreenMeasure r s)=0
  rw [←integral_add I J]
  change (∫x,infiniteCubicStrongSource n α j x*measuredGraphHeight g x+cubicGraphWeakDensity h g x ∂compactGreenMeasure r s)=0
  have E:(fun x=>infiniteCubicStrongSource n α j x*measuredGraphHeight g x+cubicGraphWeakDensity h g x)=
      fun x=>infiniteCubicRadialGreenDensity n α j g x.1 x.2+infiniteCubicAngularGreenDensity n α j g x.1 x.2:=by
    funext x
    unfold infiniteCubicStrongSource measuredGraphHeight cubicGraphWeakDensity infiniteCubicRadialGreenDensity
      infiniteCubicAngularGreenDensity physicalCubicRadialCurrent physicalCubicAngularCurrent cubicWeakMultiplier
      fullCross crossDensity linearRadial linearAngular measuredGraphR measuredGraphA
    ring
  rw [E,integral_add (infinite_compact_cubic_green_integrability H α O G R RS S).1
      (infinite_compact_cubic_green_integrability H α O G R RS S).2,
    infinite_compact_cubic_radial_green_zero H α O G R RS S E0 E1,
    infinite_compact_cubic_angular_green_zero H α O G P R RS S,add_zero]

#print axioms infinite_compact_cubic_source_green
end AdS4CFT3.DiskQES.Angular
