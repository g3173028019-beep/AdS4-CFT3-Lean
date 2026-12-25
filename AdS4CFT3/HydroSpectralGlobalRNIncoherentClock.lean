import AdS4CFT3.HydroSpectralGlobalRNPhaseSelection

/-!
# The source which has no sound ambiguity on the diffusive clock

Projection orthogonal to the acoustic source vector removes the entire
interval of long-time cluster responses without averaging over phases.
Conversely the interval degenerates only for such a projection in at
least one of the two detectors.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem no_phase_ambiguity_iff {a ν τ : ℝ} (ap : 0<a) (u v : Source) :
    (∀L∈Icc (-1:ℝ) 1,phaseValue a ν τ u v L=phaseValue a ν τ u v 0) ↔
    acousticCharge a ν u=0 ∨ acousticCharge a ν v=0 := by
  have wp:0<RN.soundWeight a := by unfold RN.soundWeight; positivity
  have f:2*Real.pi*RN.soundWeight a≠0 := by positivity
  have e:Real.exp (-(RN.soundWidth a)*τ)≠0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    have h':=h 1 (by constructor <;> norm_num)
    simp only [phaseValue,mul_one,mul_zero,add_zero,add_eq_left] at h'
    have p:(2*Real.pi*RN.soundWeight a)*(acousticCharge a ν u*acousticCharge a ν v)*
        Real.exp (-(RN.soundWidth a)*τ)=0 := by
      simpa only [acousticResidue,mul_assoc] using h'
    exact mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right e)).resolve_left f)
  · rintro (h|h) L _ <;> simp [phaseValue,acousticResidue,h]

/-- With at least one incoherent detector the entire late-time range
collapses onto the pure diffusion exponential; its susceptibility
normalization is the complete, not a fitted, central spectral area. -/
theorem incoherent_singleton {a ν c τ Y : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c)
    (cs : c^2=1/2) (tp : 0<τ) (u v : Source) (inc : acousticCharge a ν u=0 ∨ acousticCharge a ν v=0) :
    (∃q t : ℕ → ℝ, (∀n,0<q n) ∧ Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun n=>(q n)^2*|t n|) atTop (𝓝 τ) ∧
      Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)) atTop (𝓝 Y)) ↔
      Y=Real.pi*(centralVertex a u v/RN.diffWidth a)*Real.exp (-(RN.diffWidth a)*τ) := by
  rw [diffusive_cluster_set ap ha vn cp cs tp u v]
  have h:∀L∈Icc (-1:ℝ) 1,phaseValue a ν τ u v L=phaseValue a ν τ u v 0 :=
    (no_phase_ambiguity_iff ap u v).mpr inc
  constructor
  · rintro ⟨L,p,rfl⟩; rw [h L p]; simp [phaseValue]
  · intro y; exact ⟨0,by constructor <;> norm_num,by simpa [phaseValue] using y⟩

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
