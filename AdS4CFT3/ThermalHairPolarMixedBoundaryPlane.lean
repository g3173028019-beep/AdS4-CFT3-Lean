import AdS4CFT3.ThermalHairPolarCanonicalStress

/-!
# Physical fixed-coupling Robin response on the true longitudinal plane

The nonlinear ordered branch is at fixed qCritical(μ), not a fluctuation
with its logarithmic BF coefficient forcibly set to zero. Construct the
two-source problem (metric size, j=κα−β), in the archive's driving-sign
convention, from the actual two waves. Under μ→μ′ both β and κ run,
so the determinant and the physical Robin source do not.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Filter Set Hamilton Ingoing
open scoped Topology

def robinSource (κ α β : ℂ) := κ*α-β
def robinPencil (P : SourceMatrix) (b₀ b₁ κ : ℂ) : SourceMatrix where
  metricFromSize:=P.metricFromSize
  metricFromScalar:=P.metricFromScalar
  bfFromSize:=robinSource κ P.bfFromSize b₀
  bfFromScalar:=robinSource κ P.bfFromScalar b₁

theorem robin_scale (κ α β t : ℂ) : robinSource (κ+t) α (β+t*α)=robinSource κ α β := by
  dsimp [robinSource];ring

theorem physical_robin_scale (μ : ℝ) (α β : ℂ) :
    robinSource (qCritical μ:ℂ) α (β+(log μ:ℂ)*α)=robinSource (qCritical 1:ℂ) α β := by
  simp [qCritical,robinSource];ring

theorem robin_pencil_entries (P : SourceMatrix) (b₀ b₁ κ c s : ℂ) :
    (robinPencil P b₀ b₁ κ).metric c s=P.metric c s ∧
    (robinPencil P b₀ b₁ κ).scalar c s=robinSource κ (P.scalar c s) (c*b₀+s*b₁) := by
  constructor
  · rfl
  · dsimp [robinPencil,SourceMatrix.scalar,robinSource];ring

theorem robin_pencil_runs (P : SourceMatrix) (b₀ b₁ κ t : ℂ) :
    robinPencil P (b₀+t*P.bfFromSize) (b₁+t*P.bfFromScalar) (κ+t)=robinPencil P b₀ b₁ κ := by
  cases P
  simp [robinPencil,robin_scale]

theorem robin_determinant (P : SourceMatrix) (b₀ b₁ κ : ℂ) :
    (robinPencil P b₀ b₁ κ).det=κ*P.det-(P.metricFromSize*b₁-P.metricFromScalar*b₀) := by
  dsimp [robinPencil,robinSource,SourceMatrix.det];ring

theorem ObservedPlane.mixed_trace {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) (κ c s : ℂ) {μ : ℝ} (p : 0<μ) :
    let α:=P.scalar c s;let β:=c*b₀+s*b₁+(log μ:ℂ)*α
    BoundaryData μ (superpose c s u v) (P.metric c s) α β ∧
    robinSource (κ+(log μ:ℂ)) α β=(robinPencil P b₀ b₁ κ).scalar c s := by
  refine ⟨(M.observation c s).initialBF μ p,?_⟩
  exact (robin_scale ..).trans (robin_pencil_entries P b₀ b₁ κ c s).2.symm

theorem ObservedPlane.mixed_sourceless {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) (κ : ℂ) {μ : ℝ} (p : 0<μ) {r : ℝ} (e : R<r) :
    (robinPencil P b₀ b₁ κ).det=0 ↔ ∃ c s α β : ℂ,superpose c s u v r≠0 ∧
      BoundaryData μ (superpose c s u v) 0 α β ∧ robinSource (κ+(log μ:ℂ)) α β=0 := by
  let G:=robinPencil P b₀ b₁ κ
  constructor
  · intro d;obtain ⟨c,s,nonzero,m,a⟩:=G.sourceless_iff.mpr d
    obtain ⟨B,b⟩:=M.mixed_trace κ c s p
    have mz:P.metric c s=0:=m
    refine ⟨c,s,_,_,?_,by simpa only [mz] using B,b.trans a⟩
    intro w;obtain ⟨x,y⟩:=M.dirichlet.independent r e c s w
    exact nonzero.elim (fun n=>n x) (fun n=>n y)
  · rintro ⟨c,s,α,β,n,B,zero⟩
    have v:=M.mixed_trace κ c s p
    obtain ⟨m,x,y⟩:=v.1.unique p B
    apply G.sourceless_iff.mp;refine ⟨c,s,?_,m,?_⟩
    · by_contra! k;exact n (by simp [superpose,k.1,k.2])
    · rw [←v.2,y,x];exact zero

theorem ObservedPlane.mixed_response {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) (κ : ℂ) (d : (robinPencil P b₀ b₁ κ).det≠0)
    (m j : ℂ) :
    let G:=robinPencil P b₀ b₁ κ
    let c:=G.sizeAt m j;let s:=G.matterAt m j;let w:=superpose c s u v
    ∃ ξ t L : ℝ→ℂ,
      Tendsto (canonicalAngular D S z (fun r=>w r 0) ξ t L) atTop (𝓝 (sourceReadout G h₀ h₁ m j/2)) ∧
      (∀μ : ℝ,0<μ → ∃ α β : ℂ,StrongBF μ (gaugeMatterField φ ξ (fun r=>w r 3)) α β ∧
        α=sourceReadout G P.bfFromSize P.bfFromScalar m j ∧ robinSource (κ+(log μ:ℂ)) α β=j) ∧
      SliceEquations g γ R lam D S φ z (fun r=>w r 0) (fun r=>w r 1) (fun r=>w r 2) (fun r=>w r 3) := by
  let G:=robinPencil P b₀ b₁ κ;let c:=G.sizeAt m j;let s:=G.matterAt m j
  obtain ⟨xm,xj⟩:=(G.dirichlet_iff d m j c s).mpr ⟨rfl,rfl⟩
  obtain ⟨ξ,t,L,_,_,T,B⟩:=(M.observation c s).canonical
  refine ⟨ξ,t,L,?_,?_,M.dirichlet.physical c s⟩
  · simpa only [c,s,readout_numerator] using T
  · intro μ p;refine ⟨_,_,B μ p,readout_numerator G _ _ m j,?_⟩
    exact (M.mixed_trace κ c s p).2.trans xj

#print axioms ObservedPlane.mixed_sourceless
#print axioms ObservedPlane.mixed_response
end AdS4CFT3.Scalar.Thermal.Polar.UV
