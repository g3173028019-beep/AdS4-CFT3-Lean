import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticFrequency
import AdS4CFT3.ThermalHairPolarStaticHamiltonianCore

/-!
# Exact z=0 projection of the regularized nonstatic original system

The shift coefficient j=J/z is now an auxiliary regular
variable. At q=z²=0 the original divided constraint is
replaced by its polynomial continuation. Wherever the
background redshift slope Z does not vanish, that
constraint fixes C′ to the *archived undivided static
Hamiltonian area velocity*. The four remaining physical
variables obey precisely that true static system.
This ordinary-exterior compatibility is necessary, but
does not by itself prove holomorphic extension of a
horizon-normalized boundary determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

def staticProject (u:Cell):AdS4CFT3.Scalar.Thermal.Polar.StaticCore.State:=
  ⟨u 0,u 2,u 3,u 4⟩

theorem zero_constraint_area {Z:ℂ} (Zn:Z≠0) (r d s p b γ l:ℂ) (u:Cell)
    (C:regularConstraint r d s Z p b γ l 0 u=0):
    regularOffSlope r d s Z p γ l u=
      AdS4CFT3.Scalar.Thermal.Polar.StaticCore.areaVelocity r d s Z p b γ l (staticProject u):=by
  unfold regularConstraint regularHamiltonianLoad at C
  unfold AdS4CFT3.Scalar.Thermal.Polar.StaticCore.areaVelocity staticProject
  apply (eq_div_iff Zn).mpr
  simp only [zero_mul,zero_div,zero_add,sub_zero] at C
  linear_combination C

theorem zero_velocity_is_true_static {Z:ℂ} (Zn:Z≠0) (r d s p b M γ l:ℂ) (u:Cell)
    (C:regularConstraint r d s Z p b γ l 0 u=0):
    staticProject (regularVelocity r d s Z p b M γ l 0 u)=
      AdS4CFT3.Scalar.Thermal.Polar.StaticCore.evolution r d s Z p b M γ l (staticProject u):=by
  unfold regularVelocity
  rw [zero_constraint_area Zn r d s p b γ l u C]
  dsimp [staticProject,AdS4CFT3.Scalar.Thermal.Polar.StaticCore.evolution,pack]
  congr 1 <;> ring

theorem true_static_projected_jets {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l:ℂ}
    (zn:∀r>R,Z r≠0) {u:ℝ→Cell}
    (W:RegularizedOnShell R d s Z p b M γ l 0 u):
    ∀r>R,
      let V:=AdS4CFT3.Scalar.Thermal.Polar.StaticCore.evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ l (staticProject (u r))
      HasDerivAt (fun t=>(staticProject (u t)).lapse) V.lapse r ∧
      HasDerivAt (fun t=>(staticProject (u t)).area) V.area r ∧
      HasDerivAt (fun t=>(staticProject (u t)).matter) V.matter r ∧
      HasDerivAt (fun t=>(staticProject (u t)).normal) V.normal r:=by
  intro r hr
  have eq:=zero_velocity_is_true_static (zn r hr) r (d r) (s r) (p r) (b r) (M r) γ l (u r) (W.constraint r hr)
  rw [←eq]
  exact ⟨hasDerivAt_pi.mp (W.wave r hr) 0,hasDerivAt_pi.mp (W.wave r hr) 2,
    hasDerivAt_pi.mp (W.wave r hr) 3,hasDerivAt_pi.mp (W.wave r hr) 4⟩

#print axioms true_static_projected_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
