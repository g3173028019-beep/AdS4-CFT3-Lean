import AdS4CFT3.ThermalHairPolarUVMomentumReadout
import AdS4CFT3.ThermalHairPolarOrderedPhysicalRobin

/-!
# Three actual boundary observations on the original compact family

The ordered Cauchy-to-boundary calculation gives both independent tensor
projections (shape and momentum), as well as the scalar finite part.
The present result uses the actual Einstein momentum equation; it is
not a Ward-identity definition of the time-angular response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Filter Set Real Hamilton Ingoing
open scoped Topology

structure JointResponse (R lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (m h j α β : ℂ) : Prop where
  cutoff : CutoffResponse R lam D S φ z w m h α β
  normal : Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j)
  observations : ∃ ξ t L : ℝ→ℂ,
    Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (h/2)) ∧
    Tendsto (canonicalMomentum D S z lam (fun r=>w r 2) ξ t L) atTop (𝓝 (-(j+z*h)/2)) ∧
    (∀ μ : ℝ,0<μ → StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α (β+(log μ:ℂ)*α))

theorem joint_of_solution {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z m h α β : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3))
    (M : CutoffResponse R lam D S φ z w m h α β) : ∃ j : ℂ,JointResponse R lam D S φ z w m h j α β :=
  ⟨_,M,(second_shift_readout A F Z W K.momentum M.metrics).2,true_joint_momentum A F Z W K.momentum M⟩

theorem second_normal_linear {u v : ℝ→Vec} {z m n j k : ℂ}
    (U : Tendsto (fun r : ℝ=>(r:ℂ)^2*u r 1-2*z*(r:ℂ)*m) atTop (𝓝 j))
    (V : Tendsto (fun r : ℝ=>(r:ℂ)^2*v r 1-2*z*(r:ℂ)*n) atTop (𝓝 k)) (c s : ℂ) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*superpose c s u v r 1-2*z*(r:ℂ)*(c*m+s*n)) atTop (𝓝 (c*j+s*k)) := by
  apply ((U.const_mul c).add (V.const_mul s)).congr'
  filter_upwards with r;change c*(_-_)+s*(_-_)=_* (c*u r 1+s*v r 1)-_;ring

structure JointPlane (g γ R lam : ℝ) (D S φ τ : ℝ→ℝ) (z : ℂ) (u v : ℝ→Vec) (P : SourceMatrix)
    (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ) : Prop where
  observed : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁
  joint : ∀ c s : ℂ,JointResponse R lam D S φ z (superpose c s u v)
    (P.metric c s) (c*h₀+s*h₁) (c*j₀+s*j₁) (P.scalar c s) (c*b₀+s*b₁)

theorem combine_joint {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r)
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) :
    ∃ j₀ j₁ : ℂ,JointPlane g γ R lam D S φ τ z u v P h₀ h₁ j₀ j₁ b₀ b₁ := by
  let Q:=M.dirichlet
  have joint (c s : ℂ) :=joint_of_solution A F Z (fun r e=>combined_ode Q.sizeSeed Q.scalarSeed c s e) (Q.physical c s) (M.observation c s)
  obtain ⟨j₀,U⟩:=joint 1 0;obtain ⟨j₁,V⟩:=joint 0 1
  have u₀:Tendsto (fun r : ℝ=>(r:ℂ)^2*u r 1-2*z*(r:ℂ)*P.metricFromSize) atTop (𝓝 j₀):=by
    simpa [superpose,SourceMatrix.metric] using U.normal
  have v₀:Tendsto (fun r : ℝ=>(r:ℂ)^2*v r 1-2*z*(r:ℂ)*P.metricFromScalar) atTop (𝓝 j₁):=by
    simpa [superpose,SourceMatrix.metric] using V.normal
  refine ⟨j₀,j₁,M,?_⟩
  intro c s;obtain ⟨j,J⟩:=joint c s
  have y:j=c*j₀+s*j₁:=tendsto_nhds_unique J.normal (second_normal_linear u₀ v₀ c s)
  exact y ▸ J

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton Polar.Ingoing Polar.UV
open scoped Topology

theorem actual_ordered_polar_stress_wave_plane (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (P : SourceMatrix) (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ),
      JointPlane g γ R lam D S Φ τ z u v P h₀ h₁ j₀ j₁ b₀ b₁ := by
  filter_upwards [actual_ordered_polar_observable_plane g γ,actual_ordered_polar_background g γ,
    actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ] with a H A F Z
  dsimp only;intro lam z lp hz
  obtain ⟨u,v,P,h,k,b,t,M⟩:=H lam z lp hz
  obtain ⟨j,l,Q⟩:=combine_joint A F.2 (fun r e=>(Z r e).2) M
  exact ⟨u,v,P,h,k,j,l,b,t,Q⟩

#print axioms actual_ordered_polar_stress_wave_plane
end AdS4CFT3.Scalar.Thermal
