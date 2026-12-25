import AdS4CFT3.ThermalHairPolarMixedBoundaryPlane
import AdS4CFT3.ThermalHairVariationalBoundary

/-!
# Matching the actual nonlinear branch's fixed Robin coupling

This ties the fluctuation boundary condition to the same qCritical(μ)
that the nonlinear finite-hair equilibrium actually obeys. Both the
equilibrium and the perturbation are stated without dividing by a BF
coefficient, so a vanishing coefficient at the bald saddle is harmless.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Filter Set Real Hamilton Ingoing
open scoped Topology

def physicalPencil (P : SourceMatrix) (b₀ b₁ : ℂ) := robinPencil P b₀ b₁ (qCritical 1:ℂ)

theorem physicalPencil.same_at_cut (P : SourceMatrix) (b₀ b₁ : ℂ) (μ : ℝ) :
    robinPencil P (b₀+(log μ:ℂ)*P.bfFromSize) (b₁+(log μ:ℂ)*P.bfFromScalar) (qCritical μ:ℂ)=physicalPencil P b₀ b₁ := by
  have h:(qCritical μ:ℂ)=(qCritical 1:ℂ)+(log μ:ℂ):=by simp [qCritical]
  rw [h];exact robin_pencil_runs ..

theorem ObservedPlane.physical_Robin_test {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) {μ : ℝ} (p : 0<μ) {r : ℝ} (e : R<r) :
    (physicalPencil P b₀ b₁).det=0 ↔ ∃ c s α β : ℂ,superpose c s u v r≠0 ∧
      BoundaryData μ (superpose c s u v) 0 α β ∧ β=(qCritical μ:ℂ)*α := by
  have Q:=M.mixed_sourceless (qCritical 1:ℂ) p e
  have id (x y : ℂ) : robinSource ((qCritical 1:ℂ)+(log μ:ℂ)) x y=0 ↔ y=(qCritical μ:ℂ)*x:=by
    have h:(qCritical μ:ℂ)=(qCritical 1:ℂ)+(log μ:ℂ):=by simp [qCritical]
    rw [h];unfold robinSource;rw [sub_eq_zero,eq_comm]
  refine Q.trans ?_
  constructor <;> rintro ⟨c,s,x,y,n,B,d⟩
  · exact ⟨c,s,x,y,n,B,(id x y).mp d⟩
  · exact ⟨c,s,x,y,n,B,(id x y).mpr d⟩

theorem ObservedPlane.physical_Robin_driven {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) (d : (physicalPencil P b₀ b₁).det≠0)
    (m j : ℂ) {μ : ℝ} (p : 0<μ) :
    let G:=physicalPencil P b₀ b₁;let c:=G.sizeAt m j;let s:=G.matterAt m j;let w:=superpose c s u v
    ∃ (ξ t L : ℝ→ℂ) (α β : ℂ),
      BoundaryData μ w m α β ∧ StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α β ∧
      (qCritical μ:ℂ)*α-β=j ∧ α=sourceReadout G P.bfFromSize P.bfFromScalar m j ∧
      Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (sourceReadout G h₀ h₁ m j/2)) := by
  let G:=physicalPencil P b₀ b₁;let c:=G.sizeAt m j;let s:=G.matterAt m j
  obtain ⟨ξ,t,L,T,B,_⟩:=M.mixed_response (qCritical 1:ℂ) d m j
  obtain ⟨x,y,U,xe,drive⟩:=B μ p
  obtain ⟨ms,_⟩:=(G.dirichlet_iff d m j c s).mpr ⟨rfl,rfl⟩
  have V:=(M.observation c s).initialBF μ p
  have source:P.scalar c s=x:=(readout_numerator G P.bfFromSize P.bfFromScalar m j).trans xe.symm
  have drive2:robinSource ((qCritical 1:ℂ)+(log μ:ℂ)) (P.scalar c s) (c*b₀+s*b₁+(log μ:ℂ)*P.scalar c s)=j:=
    (M.mixed_trace _ c s p).2.trans ((G.dirichlet_iff d m j c s).mpr ⟨rfl,rfl⟩).2
  have y0:c*b₀+s*b₁+(log μ:ℂ)*P.scalar c s=y:=by
    unfold robinSource at drive drive2;rw [source] at drive2 ⊢;linear_combination drive-drive2
  have m0:P.metric c s=m:=ms
  refine ⟨ξ,t,L,x,y,?_,U,?_,xe,T⟩
  · rw [m0,y0,source] at V;exact V
  · have h:(qCritical μ:ℂ)=(qCritical 1:ℂ)+(log μ:ℂ):=by simp [qCritical]
    rw [h];exact drive

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Filter Set Polar Polar.Ingoing Polar.UV Polar.Hamilton
open scoped Topology

theorem actual_ordered_polar_fixed_coupling (μ g γ : ℝ) (μp : 0<μ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    qFamilyBeta (qTR g γ) id (qTY g γ) μ a=qCritical μ*qFamilyAlpha (qTR g γ) id a ∧
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (P : SourceMatrix) (h₀ h₁ b₀ b₁ : ℂ),ObservedPlane g γ R lam D S Φ τ z u v P h₀ h₁ b₀ b₁ ∧
      (∀r,R<r → ((physicalPencil P b₀ b₁).det=0 ↔ ∃ c s α β : ℂ,superpose c s u v r≠0 ∧
        BoundaryData μ (superpose c s u v) 0 α β ∧ β=(qCritical μ:ℂ)*α)) := by
  filter_upwards [actual_ordered_polar_observable_plane g γ] with a H
  dsimp only;refine ⟨fixed_family_robin_coefficients μp g γ a,?_⟩
  intro lam z lp hz;obtain ⟨u,v,P,h,k,b,t,M⟩:=H lam z lp hz
  exact ⟨u,v,P,h,k,b,t,M,fun r e=>M.physical_Robin_test μp e⟩

#print axioms actual_ordered_polar_fixed_coupling
#print axioms ObservedPlane.physical_Robin_driven
end AdS4CFT3.Scalar.Thermal
