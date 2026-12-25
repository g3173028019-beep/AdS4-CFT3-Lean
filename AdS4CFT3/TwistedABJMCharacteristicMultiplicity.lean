import AdS4CFT3.TwistedABJMMonicCoefficientChart
import Mathlib.Algebra.Polynomial.Derivative
/-! # Exact multiplicity of a limiting Weyl root in the cleared equation
The number of gauge labels coalescing at a root is the multiplicity
carried by the entire node characteristic. Because the true
monic remainder vanishes at every limit of distinct regular
vacua, the limiting same-node scalar Bethe polynomial has that
entire multiplicity, not just an ordinary simple root. In
particular two colliding labels force its first derivative to
vanish, independently of the behavior of the other node. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

def fiberMultiplicity(x:J→ℂ)(a:ℂ):ℕ:=((univ:Finset J).filter (fun i=>x i=a)).card

theorem characteristic_fiber_power_dvd(x:J→ℂ)(a:ℂ):
    (X-C a)^fiberMultiplicity x a∣characteristic x:=by
  let S:Finset J:=univ.filter (fun i=>x i=a)
  have E:(∏i∈S,(X-C (x i)))=(X-C a)^fiberMultiplicity x a:=by
    rw [show (∏i∈S,(X-C (x i)))=∏i∈S,(X-C a) from
      prod_congr rfl (fun i h=>by rw [(mem_filter.mp h).2])]
    rw [prod_const]
    rfl
  rw [←E,characteristic]
  exact prod_dvd_prod_of_subset S univ _ (subset_univ _)

theorem characteristic_dvd_preserves_fiber_multiplicity(x:J→ℂ)(a:ℂ){p:ℂ[X]}
    (H:characteristic x∣p):(X-C a)^fiberMultiplicity x a∣p:=
  (characteristic_fiber_power_dvd x a).trans H

theorem fiber_multiplicity_le_actual_rootMultiplicity(x:J→ℂ)(a:ℂ){p:ℂ[X]}
    (nz:p≠0)(H:characteristic x∣p):
    fiberMultiplicity x a≤p.rootMultiplicity a:=
  (le_rootMultiplicity_iff nz).mpr (characteristic_dvd_preserves_fiber_multiplicity x a H)

theorem two_distinct_labels_force_square_dvd(x:J→ℂ){i j:J}(h:i≠j)(E:x i=x j){p:ℂ[X]}
    (H:characteristic x∣p):(X-C (x i))^2∣p:=by
  have pair:({i,j}:Finset J)⊆univ.filter (fun l=>x l=x i):=by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · simp
    · simp [E.symm]
  have count:2≤fiberMultiplicity x (x i):=by
    have C:=card_le_card pair
    rw [card_insert_of_notMem (by simpa using h),card_singleton] at C
    exact C
  exact (pow_dvd_pow _ count).trans (characteristic_dvd_preserves_fiber_multiplicity x (x i) H)

theorem double_root_derivative_zero {p:ℂ[X]}{a:ℂ}(H:(X-C a)^2∣p):
    p.eval a=0∧p.derivative.eval a=0:=by
  obtain ⟨q,E⟩:=H
  rw [E,derivative_mul,derivative_pow]
  simp

theorem true_limit_all_multiplicities(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t)):
    (∀a:ℂ,(X-C a)^fiberMultiplicity ξ a∣lowerRowPolynomial k Y₀ η)∧
    (∀a:ℂ,(X-C a)^fiberMultiplicity η a∣upperRowPolynomial k τ Y₀ ξ):=by
  obtain ⟨L,U⟩:=true_limit_characteristic_divisibility k τ Y HY x y ξ η NX NZ S R W
  exact ⟨fun a=>characteristic_dvd_preserves_fiber_multiplicity ξ a L,
      fun a=>characteristic_dvd_preserves_fiber_multiplicity η a U⟩

theorem true_limit_Weyl_double_root_derivatives(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t)):
    (∀i j:J,i≠j→ξ i=ξ j→(lowerRowPolynomial k Y₀ η).derivative.eval (ξ i)=0)∧
    (∀i j:J,i≠j→η i=η j→(upperRowPolynomial k τ Y₀ ξ).derivative.eval (η i)=0):=by
  obtain ⟨L,U⟩:=true_limit_characteristic_divisibility k τ Y HY x y ξ η NX NZ S R W
  exact ⟨fun i j h e=>(double_root_derivative_zero (two_distinct_labels_force_square_dvd ξ h e L)).2,
      fun i j h e=>(double_root_derivative_zero (two_distinct_labels_force_square_dvd η h e U)).2⟩

#print axioms true_limit_all_multiplicities
#print axioms true_limit_Weyl_double_root_derivatives
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
