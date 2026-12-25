import AdS4CFT3.ThermalHairHomogeneousStaticBFLinearity
import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedBFLimits

/-!
# Genuine two-independent-control BF response of homogeneous static hair

Fix a background, its regular nonextremal tip and BF
scale. The independent static solution space is spanned
by the unit scalar and unit thermal-charge fields.
Their genuine strong BF values give a two-column matrix
with no remaining radial cutoff or assumed source map.
For real Robin deformation the physical source is
j=κ α−β in the established convention. A single
zero-frequency limit of the dynamical family does not
contain the second, thermal-charge source column.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure StaticBoundaryMatrix (P:PhysicalWeylProblem) where
  h : ℝ→ℂ
  q : ℝ→ℂ
  αa : ℂ
  βa : ℂ
  αJ : ℂ
  βJ : ℂ
  scalarColumn : ActualStaticForcedSolution P 1 0 h
  thermalColumn : ActualStaticForcedSolution P 0 1 q
  scalarBF : HomogeneousBFTrace P.mu P.s (masterField h)
    (masterOpticalNormal (realLift P.s) h (deriv h)) αa βa
  thermalBF : HomogeneousBFTrace P.mu P.s (masterField q)
    (masterOpticalNormal (realLift P.s) q (deriv q)) αJ βJ

namespace StaticBoundaryMatrix
variable {P:PhysicalWeylProblem} (M:StaticBoundaryMatrix P)
def alpha (a J:ℂ):ℂ:=a*M.αa+J*M.αJ
def beta (a J:ℂ):ℂ:=a*M.βa+J*M.βJ
def robinScalar (κ:ℝ):ℂ:=(κ:ℂ)*M.αa-M.βa
def robinThermal (κ:ℝ):ℂ:=(κ:ℂ)*M.αJ-M.βJ
def source (κ:ℝ) (a J:ℂ):ℂ:=(κ:ℂ)*M.alpha a J-M.beta a J

theorem actual_BF_trace {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (V:ActualStaticForcedSolution P a J v):
    HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) (M.alpha a J) (M.beta a J):=by
  have F:=actual_static_BF_trace_linear_pair M.scalarColumn.field M.thermalColumn.field M.scalarBF M.thermalBF a J
  have H:=A.actual_static_forced_two_basis B T V M.scalarColumn M.thermalColumn
  have D:=A.actual_static_forced_solution_linear B T M.scalarColumn M.thermalColumn a J
  exact static_scalar_eq_on_BF_congr D.field H.symm F

theorem actual_BF_unique {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β:ℂ} {v:ℝ→ℂ} (V:ActualStaticForcedSolution P a J v)
    (F:HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) α β):
    α=M.alpha a J∧β=M.beta a J:=
  homogeneous_strong_BF_pair_unique B.mupos F (M.actual_BF_trace A B T V)

theorem source_linear (κ:ℝ) (a J:ℂ):
    M.source κ a J=a*M.robinScalar κ+J*M.robinThermal κ:=by
  unfold source alpha beta robinScalar robinThermal
  ring

theorem source_fixed_radius_inverse (κ:ℝ) (dn:M.robinScalar κ≠0) (j J:ℂ):
    ∃!a,M.source κ a J=j:=by
  refine ⟨(j-J*M.robinThermal κ)/M.robinScalar κ,?_,?_⟩
  · change M.source κ ((j-J*M.robinThermal κ)/M.robinScalar κ) J=j
    rw [M.source_linear,div_mul_cancel₀ _ dn]
    ring
  · intro a e
    rw [M.source_linear] at e
    apply (eq_div_iff dn).mpr
    linear_combination e

theorem response_fixed_radius (κ:ℝ) (dn:M.robinScalar κ≠0) {a j:ℂ}
    (H:M.source κ a 0=j):
    M.alpha a 0=M.αa/M.robinScalar κ*j:=by
  have e:=H
  rw [M.source_linear,zero_mul,add_zero] at e
  unfold alpha
  field_simp [dn]
  linear_combination M.αa*e

theorem scalar_response_with_charge (κ:ℝ) (dn:M.robinScalar κ≠0) {a J j:ℂ}
    (H:M.source κ a J=j):
    M.alpha a J=(M.αa*j+(M.αJ*M.robinScalar κ-M.αa*M.robinThermal κ)*J)/M.robinScalar κ:=by
  rw [M.source_linear] at H
  apply (eq_div_iff dn).mpr
  unfold alpha
  linear_combination M.αa*H

end StaticBoundaryMatrix

theorem ActualHomogeneousJostData.actual_static_boundary_matrix_exists
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Nonempty (StaticBoundaryMatrix P):=by
  obtain ⟨h,H,_⟩:=A.actual_static_forced_global_solution B T 1 0
  obtain ⟨q,Q,_⟩:=A.actual_static_forced_global_solution B T 0 1
  obtain ⟨αa,βa,F⟩:=H.actual_static_forced_scalar_BF B T
  obtain ⟨αJ,βJ,G⟩:=Q.actual_static_forced_scalar_BF B T
  exact ⟨⟨h,q,αa,βa,αJ,βJ,H,Q,F,G⟩⟩

#print axioms StaticBoundaryMatrix.actual_BF_unique
#print axioms ActualHomogeneousJostData.actual_static_boundary_matrix_exists
#print axioms StaticBoundaryMatrix.scalar_response_with_charge
end AdS4CFT3.Scalar.Thermal.Homogeneous
