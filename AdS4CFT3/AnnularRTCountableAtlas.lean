import AdS4CFT3.AnnularRTFinitePolarAtlas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Countable regular covers approaching polar critical points

A compact surface minus its polar-axis and angular-critical set need
not have a finite regular atlas. At fixed cutoff, finite *total spatial
area*, not a UV bound on individual angular slices, is sufficient to
reassemble a countable cover. Original chart masses are nonnegative.
The zero-total case is treated explicitly so the Bochner integral's
convention on nonintegrable functions cannot masquerade as convergence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem MonotonePolarPatch.level_nonneg (m : MonotonePolarPatch) (θ : ℝ) : 0≤m.levelArea θ := by
  apply intervalIntegral.integral_nonneg m.ordered
  intro s _
  unfold bothOrientations
  apply Set.indicator_nonneg; intro x _
  exact div_nonneg (sqrt_nonneg _) (sq_nonneg _)

theorem MonotonePolarPatch.original_nonneg (m : MonotonePolarPatch) : 0≤m.originalArea := by
  rw [m.actual_coarea]; exact integral_nonneg m.level_nonneg

structure CountablePolarAtlas (p q : FiberEnd) where
  chart : ℕ→MonotonePolarPatch
  turn : ∀i,FullTurnRange (chart i)
  /-- Each regulated surface has finite raw spatial mass. No uniform
  bound in the cutoff is used. -/
  finiteMass : Summable (fun i=>(chart i).originalArea)
  ordinaryFiber : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),∃(n : ℕ) (S : PolarSkeleton p q n),
    (∑'i,(chart i).levelArea θ)=S.mass
  criticalArea : ℝ
  critical_nonneg : 0≤criticalArea

def CountablePolarAtlas.rawRegular {p q : FiberEnd} (m : CountablePolarAtlas p q) := ∑'i,(m.chart i).originalArea
def CountablePolarAtlas.fiberMass {p q : FiberEnd} (m : CountablePolarAtlas p q) (θ : ℝ) := ∑'i,(m.chart i).levelArea θ
def CountablePolarAtlas.area {p q : FiberEnd} (m : CountablePolarAtlas p q) := m.rawRegular+m.criticalArea

theorem CountablePolarAtlas.total_regular {p q : FiberEnd} (m : CountablePolarAtlas p q) :
    m.rawRegular=∫θ,m.fiberMass θ := by
  have norms (i : ℕ) : (∫θ,‖(m.chart i).levelArea θ‖)=(m.chart i).originalArea := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg ((m.chart i).level_nonneg _)]; exact (m.chart i).actual_coarea.symm
  have T := integral_tsum_of_summable_integral_norm (fun i=>(m.chart i).level_integrable) (by
    simpa only [norms] using m.finiteMass)
  change _ = ∫θ,(∑'i,(m.chart i).levelArea θ)
  simpa only [←MonotonePolarPatch.actual_coarea,CountablePolarAtlas.rawRegular] using T

theorem CountablePolarAtlas.mass_integrable {p q : FiberEnd} (m : CountablePolarAtlas p q) :
    Integrable m.fiberMass := by
  by_cases pos : m.rawRegular≠0
  · apply Integrable.of_integral_ne_zero; rwa [←m.total_regular]
  have Z : m.rawRegular=0 := not_ne_iff.mp pos
  have each (i : ℕ) : (m.chart i).levelArea=ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (m.chart i).level_nonneg (m.chart i).level_integrable).mp
    rw [←(m.chart i).actual_coarea]
    apply le_antisymm _ (m.chart i).original_nonneg
    rw [←Z]; exact m.finiteMass.le_tsum i (fun j _=>(m.chart j).original_nonneg)
  apply (integrable_zero _ _ _).congr
  filter_upwards [eventually_countable_forall.mpr each] with θ E
  change 0=∑'i,(m.chart i).levelArea θ
  simp only [show ∀i,(m.chart i).levelArea θ=0 from E,tsum_zero]

theorem CountablePolarAtlas.supported {p q : FiberEnd} (m : CountablePolarAtlas p q)
    {θ : ℝ} (out : θ∉Ioc 0 (2*π)) : m.fiberMass θ=0 := by
  unfold fiberMass; simp only [level_zero_outside _ (m.turn _) out,tsum_zero]

def CountablePolarAtlas.toSliced {p q : FiberEnd} (m : CountablePolarAtlas p q) : SlicedPlateau p q where
  regularMass := m.fiberMass
  components := m.ordinaryFiber
  integrable := m.mass_integrable.intervalIntegrable
  criticalArea := m.criticalArea
  criticalNonnegative := m.critical_nonneg

theorem CountablePolarAtlas.physical_area {p q : FiberEnd} (m : CountablePolarAtlas p q) : m.area=m.toSliced.area := by
  unfold area SlicedPlateau.area toSliced; dsimp
  rw [m.total_regular,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  congr 1; exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ out=>m.supported out)).symm

theorem countable_cover_limit {r R area : ℝ} (rp : 0<r) (sep : r<R) (raw : ℝ→ℝ)
    (charts : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃m:CountablePolarAtlas (circularRim r δ) (circularRim R δ),m.area=raw δ)
    (finite : Tendsto (fun δ=>raw δ/(2*π)-(r+R)/δ) (𝓝[>] 0) (𝓝 area)) :
    2*optimizedHalf (boundaryWidth r R)≤area := by
  apply unpaired_fixed_round_limit rp sep raw _ finite
  filter_upwards [charts] with δ ⟨m,e⟩; exact ⟨m.toSliced,m.physical_area.symm.trans e⟩

#print axioms CountablePolarAtlas.physical_area
#print axioms countable_cover_limit
end AdS4CFT3.AnnularRT
