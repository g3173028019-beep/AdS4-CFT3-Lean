import AdS4CFT3.ThermalHairPolarSourceFreeStress

/-!
# What an actual source-free exceptional-frequency witness must satisfy

The compact harmonic kinematic zero alone does not produce a mode. If
the independently realized Robin determinant vanishes there as well, the
same nonzero incoming solution at every exterior radius obeys both the
BF boundary condition and the Einstein shear–scalar mixing relation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton Ingoing Ensemble
open scoped Topology

theorem JointPlane.exceptional_witness {g γ R μ lam : ℝ} {D S φ τ : ℝ→ℝ}
    {z h₀ h₁ j₀ j₁ b₀ b₁ e₀ A B : ℂ} {u v : ℝ→Vec} {S₀ : SourceMatrix}
    (M : JointPlane g γ R lam D S φ τ z u v S₀ h₀ h₁ j₀ j₁ b₀ b₁) (μp : 0<μ)
    (bg : source (qCritical μ:ℂ) A B=0) (nz : z≠0) (q : (lam:ℂ)+2*z^2=0)
    (row : ∀c s : ℂ,let h:=c*h₀+s*h₁;let σ:=h/2;let J:= -(c*j₀+s*j₁+z*h)/2
      let α:=S₀.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
      ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam (S₀.metric c s) σ e₀ A B α β)
    (pole : (physicalPencil S₀ b₀ b₁).det=0) :
    ∃ c s : ℂ,let w:=superpose c s u v;let σ:=(c*h₀+s*h₁)/2;let α:=S₀.scalar c s
      let β:=c*b₀+s*b₁+(log μ:ℂ)*α
      (∀r,R<r → w r≠0) ∧ BoundaryData μ w 0 α β ∧ source (qCritical μ:ℂ) α β=0 ∧
      ((lam:ℂ)+2)*σ=2*(γ:ℂ)*A*α := by
  let Q:=physicalPencil S₀ b₀ b₁
  obtain ⟨c,s,nonzero,m,j⟩:=Q.sourceless_iff.mpr pole
  have metric:S₀.metric c s=0:=m
  have b:=(M.observed.mixed_trace (qCritical 1:ℂ) c s μp)
  have k:(qCritical μ:ℂ)=(qCritical 1:ℂ)+(log μ:ℂ):=by simp [qCritical]
  have source0:source (qCritical μ:ℂ) (S₀.scalar c s) (c*b₀+s*b₁+(log μ:ℂ)*S₀.scalar c s)=0:=by
    rw [k];exact b.2.trans j
  have eq:=row c s;dsimp only at eq;rw [metric] at eq
  refine ⟨c,s,?_,?_,source0,exceptional_hair_mixing nz q bg source0 eq⟩
  · intro r er zero
    obtain ⟨cc,ss⟩:=M.observed.dirichlet.independent r er c s zero
    exact nonzero.elim (fun n=>n cc) (fun n=>n ss)
  · simpa only [metric] using b.1

#print axioms JointPlane.exceptional_witness
end AdS4CFT3.Scalar.Thermal.Polar.UV

