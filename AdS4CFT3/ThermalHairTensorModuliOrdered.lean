import AdS4CFT3.ThermalHairTensorModuliEinstein
import AdS4CFT3.ThermalHairTensorModuliRetarded
import AdS4CFT3.ThermalHairTensorModuliStatic

/-!
# Tensor-modulus retarded metric and its static source on the original saddle

This concerns supplied nonzero TT sections descending to the actual compact
hyperbolic quotient. It invokes no planar q=0 vector harmonic, no exact
Teichmüller multiplicity, and no boundary QFT beyond the explicit choice
of boundary conformal metric source and canonical momentum response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Filter Set
open scoped Topology
open TensorModuli

structure QCompactModuli (F : HorizonVector.Form) (g γ R : ℝ) (D S τ Φ : ℝ→ℝ) (χ : ℂ→ℂ) : Prop where
  back : ∀ r,R<r → actualPressure D S r=r^2*qPolarMultiplier g γ Φ r
  dynamic : ∀ z : ℂ,0≤z.re → z≠0 → ∃ h : ℝ→ℂ, ∃ j π : ℂ,
    Wave R S z h ∧ (∀ r,R<r → ∀ y x i l,geometricSource F y x i l D S r z h=0) ∧
    Tendsto (fun r=>h r/Jost.clockFactor z τ r) (𝓝[>]R) (𝓝 1) ∧
    j≠0 ∧ Tendsto h atTop (𝓝 j) ∧
    Tendsto (fun r=>momentum S h r-z^2*(Shear.height R S r:ℂ)*j) atTop (𝓝 π) ∧
    χ z=π/j ∧ (z.re=0 → (χ z).im=R^2*z.im/Complex.normSq j)
  interior : ∀ z : ℂ,0<z.re → AnalyticAt ℂ χ z
  edge : ∀ z : ℂ,0≤z.re → z≠0 → Tendsto χ (𝓝[Jost.retardedDomain]z) (𝓝 (χ z))
  static : Wave R S 0 (fun _=>1) ∧
    (∃ y x,(sectionTensor F y x).yy≠0 ∨ (sectionTensor F y x).yx≠0) ∧
    ∀ (h : ℝ→ℂ) (a b : ℂ),Wave R S 0 h → Tendsto h (𝓝[>]R) (𝓝 a) →
      Tendsto h atTop (𝓝 b) → a=b ∧ ∀ r,R<r → h r=b

theorem actual_ordered_compact_tensor_modulus {γ : ℝ} (coupling : γ≠0) (g : ℝ)
    {Γ : Type*} {T : Γ→HorizonVector.DeckMap} {F : HorizonVector.Form} (M : Mode T F) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,
      let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F0:=qThermalHessianF g γ a
      let S:=qArealSpeed D F0;let τ:=qArealTortoise R D F0;let Φ:=qThermalHessianPhi g γ a
      ∃ χ : ℂ→ℂ,QCompactModuli F g γ R D S τ Φ χ := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ),
    actual_ordered_shear_AdS_end coupling g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_polar_background g γ)] with a G U A
  dsimp only
  have pos:=fun (r : ℝ) (p : qTR g γ a<r)=>(A.lapse r p).le
  refine ⟨susceptibility G,fun r e=>original_pressure A e,?_,fun z p=>tensor_holomorphic G U pos p,
    fun z p n=>boundary_continuous G U pos p n,constant_is_static _ _ _,M.nonzero_boundary_metric,?_⟩
  · intro z p n
    obtain ⟨W,j,u,f⟩:=tensor_readout G U pos p n
    refine ⟨incoming G z,source G z,response G z,W,fun r e y x i l=>compact_metric_einstein G W
      (fun t h=>(A.lapse t h).ne') M e y x i l,normalized_tip G p n,j,u,f,rfl,?_⟩
    intro h
    exact canonical_absorption G U pos h (fun v=>n (Complex.ext (by simpa using h) (by simpa using v)))
  · intro h a b W t v
    have eq:=finite_static_source G W t v
    exact ⟨eq,eq ▸ (finite_static_constant G W t).1⟩

#print axioms actual_ordered_compact_tensor_modulus
end AdS4CFT3.Scalar.Thermal
