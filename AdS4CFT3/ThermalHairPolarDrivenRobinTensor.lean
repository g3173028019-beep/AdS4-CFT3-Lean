import AdS4CFT3.ThermalHairPolarStressConsistency

/-!
# The full response driven by metric and physical double-trace sources

An inverse is used only at an explicitly nonsingular point of the
physical Robin, not the Dirichlet, two-source pencil. The horizon data
are selected on the actual compact finite-hair pair, and the isotropic
shift is the variation of the verified local Legendre density.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton Ingoing Ensemble
open scoped Topology

def robinCutPressure (γ μ lam : ℝ) (D S φ : ℝ→ℝ) (κ z A B α β : ℂ) (p k c u : ℝ→ℂ) (r : ℝ) :=
  canonicalPressure γ μ D S φ z lam p k c u r+localVariation γ κ A B α β

def robinCutEnergy (γ μ lam : ℝ) (D S φ : ℝ→ℝ) (κ A B α β : ℂ) (c e u : ℝ→ℂ) (r : ℝ) :=
  canonicalEnergy γ μ D S φ lam c e u r-localVariation γ κ A B α β

structure RobinResponse (γ μ lam : ℝ) (D S φ : ℝ→ℝ) (κ z A B m j σ J e₀ α β : ℂ)
    (w : ℝ→Vec) (ξ t L : ℝ→ℂ) : Prop where
  data : BoundaryData μ w m α β
  drive : source κ α β=j
  normal : StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α β
  shear : Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 σ)
  current : Tendsto (canonicalMomentum D S z lam (fun r=>w r 2) ξ t L) atTop (𝓝 J)
  pressure : Tendsto (robinCutPressure γ μ lam D S φ κ z A B α β (boundaryTime D S z (fun r=>w r 0) ξ t)
    (boundaryMixed D S z t L) (boundarySize lam (fun r=>w r 2) ξ L) (gaugeMatterField φ ξ (fun r=>w r 3))) atTop
    (𝓝 ((1+(lam:ℂ)/2)*σ-z*J+2*(γ:ℂ)*A*j))
  energy : Tendsto (robinCutEnergy γ μ lam D S φ κ A B α β (boundarySize lam (fun r=>w r 2) ξ L)
    (boundaryShape L) (gaugeMatterField φ ξ (fun r=>w r 3))) atTop
    (𝓝 (2*((1+(lam:ℂ)/2)*σ-z*J+2*(γ:ℂ)*A*j)-2*(γ:ℂ)*(A*α+(3/2)*(source κ A B*α+A*j))))
  timeWard : z*(2*((1+(lam:ℂ)/2)*σ-z*J+2*(γ:ℂ)*A*j)-2*(γ:ℂ)*(A*α+(3/2)*(source κ A B*α+A*j)))=
    (lam:ℂ)*J-2*z*m*e₀-z*(2*(γ:ℂ)*A*j)

theorem robin_tensor_of_dirichlet {γ μ lam : ℝ} {D S φ : ℝ→ℝ} {κ z A B m j σ J e₀ α β : ℂ}
    {w : ℝ→Vec} {ξ t L : ℝ→ℂ} (d : BoundaryData μ w m α β) (drive : source κ α β=j)
    (T : FullTensor γ μ lam D S φ z σ J (pressureLimit γ lam z σ J B α)
      (energyFromTrace γ (pressureLimit γ lam z σ J B α) A B α β) α β (fun r=>w r 0) (fun r=>w r 2) (fun r=>w r 3) ξ t L)
    (ward : z*energyFromTrace γ (pressureLimit γ lam z σ J B α) A B α β=weightedEnergyLimit γ lam z m J e₀ B α) :
    RobinResponse γ μ lam D S φ κ z A B m j σ J e₀ α β w ξ t L := by
  have p:=Robin_pressure γ lam κ z σ J A B α β
  have b:=Robin_trace γ κ A B α β
  have E:=Robin_energy_constraint γ lam κ z m J e₀ A B α β
  rw [drive] at p b E
  have e:energyFromTrace γ (pressureLimit γ lam z σ J B α) A B α β-localVariation γ κ A B α β=
      2*((1+(lam:ℂ)/2)*σ-z*J+2*(γ:ℂ)*A*j)-2*(γ:ℂ)*(A*α+(3/2)*(source κ A B*α+A*j)):=by
    dsimp only [energyFromTrace];linear_combination 2*p-b
  refine ⟨d,drive,T.scalar,T.shear,T.current,?_,?_,?_⟩
  · rw [←p];exact T.pressure.add_const _
  · rw [←e];exact T.energy.sub_const _
  · rw [←e,←E,mul_sub,ward]

set_option maxHeartbeats 650000 in
theorem JointPlane.driven_full_tensor {g γ R μ lam : ℝ} {D S φ τ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r)
    (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) (P : ∀r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b)
    {z h₀ h₁ j₀ j₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {S₀ : SourceMatrix}
    (M : JointPlane g γ R lam D S φ τ z u v S₀ h₀ h₁ j₀ j₁ b₀ b₁)
    (n : (physicalPencil S₀ b₀ b₁).det≠0) (m j : ℂ) :
    let Q:=physicalPencil S₀ b₀ b₁;let c:=Q.sizeAt m j;let s:=Q.matterAt m j;let w:=superpose c s u v
    let h:=c*h₀+s*h₁;let σ:=h/2;let J:= -(c*j₀+s*j₁+z*h)/2
    let α:=S₀.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
    ∃ ξ t L : ℝ→ℂ,RobinResponse γ μ lam D S φ (qCritical μ:ℂ) z b.source b.response m j σ J
      (enthalpyValue D S) α β w ξ t L := by
  let Q:=physicalPencil S₀ b₀ b₁;let c:=Q.sizeAt m j;let s:=Q.matterAt m j;let w:=superpose c s u v
  let h:=c*h₀+s*h₁;let σ:=h/2;let J:= -(c*j₀+s*j₁+z*h)/2
  let α:=S₀.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
  let N:=M.observed.dirichlet
  have W:=fun r (e : R<r)=>combined_ode N.sizeSeed N.scalarSeed c s e
  have K:=N.physical c s
  have d0:=(Q.dirichlet_iff n m j c s).mpr ⟨rfl,rfl⟩
  have mm:S₀.metric c s=m:=d0.1
  have TR:=(M.observed.mixed_trace (qCritical 1:ℂ) c s μp)
  have k:(qCritical μ:ℂ)=(qCritical 1:ℂ)+(log μ:ℂ):=by simp [qCritical]
  have jx:source (qCritical μ:ℂ) α β=j:=by rw [k];exact TR.2.trans d0.2
  have cut:=M.observed.observation c s
  obtain ⟨ξ,t,L,X,G,I,T⟩:=full_true_tensor A F Z O P PP μp B W K cut
  have row:=tensor_time_identity A F P PP μp B K X G I T
  have raw:=second_shift_readout A F Z W K.momentum cut.metrics
  have rj:limUnder atTop (terminalMomentum D S z w)=c*j₀+s*j₁:=
    tendsto_nhds_unique raw.2 (M.joint c s).normal
  rw [mm] at row
  dsimp only [w] at rj
  rw [rj] at row T
  have data:BoundaryData μ w m α β:=by simpa only [mm] using TR.1
  exact ⟨ξ,t,L,robin_tensor_of_dirichlet (γ:=γ) (lam:=lam) (e₀:=enthalpyValue D S)
    (D:=D) (S:=S) (φ:=φ) (A:=(b.source:ℂ)) (B:=(b.response:ℂ)) data jx T row⟩

#print axioms JointPlane.driven_full_tensor
end AdS4CFT3.Scalar.Thermal.Polar.UV

