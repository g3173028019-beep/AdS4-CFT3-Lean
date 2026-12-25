import AdS4CFT3.ThermalHairShearOrderedBackground
import AdS4CFT3.ThermalHairShearOpticalResponse

/-!
# Separated odd radial readout on the actual ordered saddle

The full g,γ,a branch supplies the radial coefficients. For every formal
real separation parameter the radial gauge currents, nonzero source and
subtracted momentum are realized by the same nontrivial incoming master.
The compact hyperbolic horizon is NOT a flat translation-invariant plane:
realizing this radial sector as a global metric mode requires an admissible
co-closed vector harmonic and its curvature-shifted angular eigenvalue.
No continuum of physical momenta, or independent CFT stress normalization,
is asserted by this radial theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def QOrderedShearReadout (R q : ℝ) (z : ℂ) (D S τ : ℝ→ℝ) (h Ψ At Ax : ℝ→ℂ) (j π : ℂ) : Prop :=
  h R=1 ∧ Ψ=Jost.staticField z τ h ∧ Shear.Master R q z D S Ψ ∧
  Shear.Currents R q z D S At Ax (fun r=>Shear.iq q*Ψ r) (fun r=>z*Ψ r) ∧
  (∀ r,Shear.electric z q At Ax r=Shear.flux S Ψ r) ∧
  j≠0 ∧ Tendsto (Shear.flux S Ψ) atTop (𝓝 j) ∧
  Tendsto (fun r=>Ψ r-(Shear.height R S r:ℂ)*j) atTop (𝓝 π)

theorem actual_ordered_nonuniform_shear {γ : ℝ} (y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ q : ℝ,∀ z : ℂ,0≤z.re → z≠0 →
    let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F; let τ:=qArealTortoise R D F
    ∃ h Ψ At Ax : ℝ→ℂ,∃ j π : ℂ,QOrderedShearReadout R q z D S τ h Ψ At Ax j π ∧
      (z.re=0 → -(π/j).im=z.im/(R^2*Complex.normSq j)) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ),
    actual_ordered_shear_AdS_end y g] with a G U
  intro q z Z nz
  let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
  let S:=qArealSpeed D F
  let Ψ:=Shear.staticShear G q 1 z
  have d (r : ℝ) (_ : R<r) : 0≤D r:=(Real.exp_pos _).le
  have H:=Shear.incoming_master G q 1 Z
  obtain ⟨At,Ax,_,currents,flux⟩:=Shear.incoming_metric G q Z nz
  refine ⟨Shear.horizonField G q 1 z,Ψ,At,Ax,Shear.boundarySource R S Ψ,Shear.boundaryMomentum R S Ψ,
    ⟨Shear.horizon_field_value G q 1 Z,rfl,H,currents,flux,Shear.nonzero_boundary_drive G U q Z nz d,
    (H.boundary_readout U).1,H.strong_boundary U⟩,?_⟩
  intro z0
  have w:z.im≠0:=fun h=>nz (Complex.ext (by simpa using z0) (by simpa using h))
  exact Shear.dissipative_susceptibility G U q d z0 w

#print axioms actual_ordered_nonuniform_shear
end AdS4CFT3.Scalar.Thermal
