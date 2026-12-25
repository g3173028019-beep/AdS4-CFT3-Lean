import AdS4CFT3.ThermalHairPolarStressConsistency

/-!
# Ward restrictions on the actual source-free and exceptional compact waves

A consistency relation remains meaningful even at zeros of the boundary
pencil, where a driven inverse does not exist. In particular, at the
kinematic imaginary sound value the source-free shear and BF scalar are
tied, rather than the stress response having an automatic pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton Ingoing Ensemble
open scoped Topology

theorem JointPlane.wave_compatibility {g γ R μ lam : ℝ} {D S φ τ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r)
    (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) (P : ∀r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b)
    {z h₀ h₁ j₀ j₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {S₀ : SourceMatrix}
    (M : JointPlane g γ R lam D S φ τ z u v S₀ h₀ h₁ j₀ j₁ b₀ b₁) (c s : ℂ) :
    let h:=c*h₀+s*h₁;let σ:=h/2;let j:=c*j₀+s*j₁;let J:= -(j+z*h)/2
    let α:=S₀.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
    ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam (S₀.metric c s) σ (enthalpyValue D S) b.source b.response α β := by
  let N:=M.observed.dirichlet
  let w:=superpose c s u v
  have W:=fun r (e : R<r)=>combined_ode N.sizeSeed N.scalarSeed c s e
  have K:=N.physical c s
  have cut:=M.observed.observation c s
  obtain ⟨ξ,t,L,X,G,I,T⟩:=full_true_tensor A F Z O P PP μp B W K cut
  have id:=tensor_compatibility (tensor_time_identity A F P PP μp B K X G I T)
  have raw:=second_shift_readout A F Z W K.momentum cut.metrics
  have jd:limUnder atTop (terminalMomentum D S z w)=c*j₀+s*j₁:=tendsto_nhds_unique raw.2 (M.joint c s).normal
  dsimp only [w] at jd;simpa only [jd] using id

theorem source_free_load {γ lam : ℝ} {κ A B α β : ℂ} (equilibrium : source κ A B=0) (wave : source κ α β=0)
    (σ e₀ : ℂ) : longitudinalLoad γ lam 0 σ e₀ A B α β=((lam:ℂ)+2)*σ-2*(γ:ℂ)*A*α := by
  dsimp [source] at equilibrium wave;rw [←sub_eq_zero.mp equilibrium,←sub_eq_zero.mp wave]
  dsimp [longitudinalLoad];ring

theorem exceptional_hair_mixing {γ lam : ℝ} {z κ e₀ σ J A B α β : ℂ} (nz : z≠0) (q : (lam:ℂ)+2*z^2=0)
    (equilibrium : source κ A B=0) (wave : source κ α β=0)
    (id : ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam 0 σ e₀ A B α β) :
    ((lam:ℂ)+2)*σ=2*(γ:ℂ)*A*α := by
  have t:=exceptional_load_vanishes id nz q
  rw [source_free_load equilibrium wave] at t;exact sub_eq_zero.mp t

theorem static_sourceless_stress {γ lam : ℝ} {κ A B α β σ J : ℂ} (lp : 0<lam)
    (equilibrium : source κ A B=0) (wave : source κ α β=0)
    (id : ((lam:ℂ)+2*(0:ℂ)^2)*J=0*longitudinalLoad γ lam 0 σ 0 A B α β) :
    J=0 ∧ pressureLimit γ lam 0 σ J B α+localVariation γ κ A B α β=(1+(lam:ℂ)/2)*σ ∧
    energyFromTrace γ (pressureLimit γ lam 0 σ J B α) A B α β-localVariation γ κ A B α β=
      ((lam:ℂ)+2)*σ-2*(γ:ℂ)*A*α := by
  have p:=Robin_pressure γ lam κ 0 σ J A B α β
  have b:=source_free_trace γ κ A B α β equilibrium wave
  rw [wave] at p
  simp only [zero_mul,mul_zero,sub_zero,add_zero] at p
  refine ⟨static_current_vanishes lp id,p,?_⟩
  dsimp [energyFromTrace];linear_combination (norm:=ring) 2*p-b

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Real Polar Polar.UV Polar.Hamilton Polar.Ingoing
open scoped Topology

theorem actual_ordered_undivided_response (μ g γ : ℝ) (μp : 0<μ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    let A:=qBFAlpha R a;let B:=qBFBeta R μ a ((qTY g γ a).1)
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (M : SourceMatrix) (h₀ h₁ j₀ j₁ b₀ b₁ : ℂ),
      JointPlane g γ R lam D S φ τ z u v M h₀ h₁ j₀ j₁ b₀ b₁ ∧
      ∀ c s : ℂ,let h:=c*h₀+s*h₁;let σ:=h/2;let J:= -(c*j₀+s*j₁+z*h)/2
        let α:=M.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
        ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam (M.metric c s) σ (enthalpyValue D S) A B α β := by
  filter_upwards [actual_ordered_polar_stress_wave_plane g γ,actual_ordered_polar_background g γ,
    actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ,qThermal_path g γ] with a T A F Z path
  let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let N:=qThermalHessianF g γ a;let S:=qArealSpeed D N
  have O:Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)):=by
    apply F.1.congr'
    filter_upwards [eventually_gt_atTop R] with r er
    have nz:D r≠0:=(A.lapse r er).ne'
    change N r-r^2=D r*N r/D r-r^2;field_simp [nz]
  have B:=qRaw_pull_BF path.1.radius μp a ((qTY g γ a).1)
  dsimp only;intro lam z lp hz;obtain ⟨u,v,M,h,k,j,l,b,d,N⟩:=T lam z lp hz
  exact ⟨u,v,M,h,k,j,l,b,d,N,fun c s=>N.wave_compatibility A F.2 (fun r e=>(Z r e).2) O
    (fun r e=>path.2.self_of_nhds.scalar r e) (fun r e=>path.2.self_of_nhds.scalar₂ r e) μp B c s⟩

#print axioms actual_ordered_undivided_response
end AdS4CFT3.Scalar.Thermal

