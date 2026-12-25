import AdS4CFT3.AnnularEWSectionFiber

/-!
# Sharp least area of the regular connected entanglement-wedge cut

The input is actual countably many polar chart maps with finite sum of
their raw spatial areas, a nonnegative singular remainder, and ordinary
one-dimensional fiber gluing. No constant-angle parametrization of the
entire competitor or per-angle lower bound is assumed. At almost every
angle at least one component must separate axis from tube. An explicit
single regular hemisphere chart attains the resulting least area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

structure SectionAtlas (ι : Type) (a u : ℝ) where
  chart : ι→MonotonePolarPatch
  full : ∀i,FullTurnRange (chart i)
  finiteRaw : Summable (fun i=>(chart i).originalArea)
  fibers : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),∃(n : ℕ) (S : CrossFiber a u n),
    (∑'i,(chart i).levelArea θ)=S.mass
  singularArea : ℝ
  singularNonnegative : 0≤singularArea

variable {ι : Type} [Countable ι] {a u : ℝ}

def SectionAtlas.raw (m : SectionAtlas ι a u) := ∑'i,(m.chart i).originalArea
def SectionAtlas.mass (m : SectionAtlas ι a u) (θ : ℝ) := ∑'i,(m.chart i).levelArea θ
def SectionAtlas.area (m : SectionAtlas ι a u) := m.raw+m.singularArea

theorem SectionAtlas.chart_integral (m : SectionAtlas ι a u) : m.raw=∫θ,m.mass θ := by
  have norms (i : ι) : (∫θ,‖(m.chart i).levelArea θ‖)=(m.chart i).originalArea := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg ((m.chart i).level_nonneg _)]; exact (m.chart i).actual_coarea.symm
  have T := integral_tsum_of_summable_integral_norm (fun i=>(m.chart i).level_integrable) (by
    simpa only [norms] using m.finiteRaw)
  change _=∫θ,(∑'i,(m.chart i).levelArea θ)
  simpa only [←MonotonePolarPatch.actual_coarea,SectionAtlas.raw] using T

theorem SectionAtlas.integrable (m : SectionAtlas ι a u) : Integrable m.mass := by
  by_cases pos : m.raw≠0
  · apply Integrable.of_integral_ne_zero; rwa [←m.chart_integral]
  have Z : m.raw=0 := not_ne_iff.mp pos
  have each (i : ι) : (m.chart i).levelArea=ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (m.chart i).level_nonneg (m.chart i).level_integrable).mp
    rw [←(m.chart i).actual_coarea]
    apply le_antisymm _ (m.chart i).original_nonneg
    rw [←Z]; exact m.finiteRaw.le_tsum i (fun j _=>(m.chart j).original_nonneg)
  apply (integrable_zero _ _ _).congr
  filter_upwards [eventually_countable_forall.mpr each] with θ E
  change 0=∑'i,(m.chart i).levelArea θ; simp only [show ∀i,(m.chart i).levelArea θ=0 from E,tsum_zero]

theorem SectionAtlas.full_mass (m : SectionAtlas ι a u) :
    m.raw=∫θ in 0..2*π,m.mass θ := by
  rw [m.chart_integral,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
  intro θ out
  unfold mass
  simp only [level_zero_outside _ (m.full _) out,tsum_zero]

theorem SectionAtlas.geometric_bound (A : 0<a) (m : SectionAtlas ι a u) :
    (2*π)*(1/a-1)≤m.area := by
  have ae : (fun _:ℝ=>1/a-1) ≤ᵐ[volume.restrict (Icc 0 (2*π))] m.mass :=
    m.fibers.mono (fun θ ⟨_,S,e⟩=>by
      change 1/a-1≤∑'i,(m.chart i).levelArea θ
      rw [e]; exact S.calibration A)
  have M := intervalIntegral.integral_mono_ae_restrict (by positivity : (0:ℝ)≤2*π)
    intervalIntegrable_const m.integrable.intervalIntegrable ae
  rw [intervalIntegral.integral_const,←m.full_mass] at M
  simp only [sub_zero,smul_eq_mul] at M
  exact M.trans (le_add_of_nonneg_right m.singularNonnegative)

def centralAtlas (A : a∈Ioo (0:ℝ) 1) (u : ℝ) : SectionAtlas (Fin 1) a u where
  chart := fun _=>(centralCap A u).patch
  full := fun _=>(centralCap A u).full_turn
  finiteRaw := Summable.of_finite
  fibers := by
    filter_upwards [ae_full_turn_inside] with θ E
    refine ⟨1,capFiber A u θ,?_⟩
    simp [tsum_fintype,cap_fiber_area,(centralCap A u).level_inside E]
  singularArea := 0
  singularNonnegative := le_rfl

theorem central_atlas_area (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    (centralAtlas A u).area=(2*π)*(1/a-1) := by
  simp [SectionAtlas.area,SectionAtlas.raw,centralAtlas,tsum_fintype,cap_original_area]

def sectionSpectrum (a u : ℝ) : Set ℝ := {x | ∃(ι : Type) (_ : Countable ι) (m : SectionAtlas ι a u),m.area=x}

theorem connected_section_minimum (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    IsLeast (sectionSpectrum a u) ((2*π)*(1/a-1)) := by
  refine ⟨⟨Fin 1,inferInstance,centralAtlas A u,central_atlas_area A u⟩,?_⟩
  intro x h
  obtain ⟨κ,inst,m,rfl⟩ := h
  haveI : Countable κ := inst
  exact m.geometric_bound A.1

#print axioms SectionAtlas.geometric_bound
#print axioms connected_section_minimum
end AdS4CFT3.AnnularRT.Wedge
