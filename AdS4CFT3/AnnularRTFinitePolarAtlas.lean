import AdS4CFT3.AnnularRTUnsignedPatches
import AdS4CFT3.AnnularRTOrdinarySlices

/-!
# Real-chart theorem for finite multivalued annular competitors

The input area is a sum of original unadapted chart Gram integrals, not
an angle-integral postulated to equal the physical area. Local change of
variables and Fubini derive the coarea identity. At regular angular
levels one checks only component incidence and the gluing of unsigned
chart lengths. No symmetry, topology, waist selection, or preassigned
rim pairing is used. Smooth or rectifiable surfaces outside this explicit
finite-chart presentation still require a separate realization theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def FullTurnRange (m : MonotonePolarPatch) : Prop := ∀s∈Ioc m.lo m.hi,
  0≤min (m.map.jet s (m.start s)).angle (m.map.jet s (m.stop s)).angle ∧
  max (m.map.jet s (m.start s)).angle (m.map.jet s (m.stop s)).angle≤2*π

theorem level_zero_outside (m : MonotonePolarPatch) (F : FullTurnRange m) {θ : ℝ} (out : θ∉Ioc 0 (2*π)) :
    m.levelArea θ=0 := by
  unfold MonotonePolarPatch.levelArea; rw [intervalIntegral.integral_of_le m.ordered]
  apply setIntegral_eq_zero_of_forall_eq_zero; intro s S
  apply Set.indicator_of_notMem
  intro H
  exact out ⟨(F s S).1.trans_lt H.1,H.2.trans (F s S).2⟩

theorem original_area_on_circle (m : MonotonePolarPatch) (F : FullTurnRange m) :
    m.originalArea=∫θ in 0..2*π,m.levelArea θ := by
  rw [m.actual_coarea,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h=>level_zero_outside m F h)).symm

structure FinitePolarAtlas (p q : FiberEnd) (patches : ℕ) where
  chart : Fin patches→MonotonePolarPatch
  turn : ∀i,FullTurnRange (chart i)
  /-- At each regular polar angle, equality is a one-dimensional gluing
  of the pieces of the ordinary compact fiber, not a 2D coarea axiom. -/
  ordinaryFiber : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),∃(n : ℕ) (S : PolarSkeleton p q n),
    (∑i,(chart i).levelArea θ)=S.mass
  /-- A possible positive-measure critical set is not discarded. -/
  criticalArea : ℝ
  critical_nonneg : 0≤criticalArea

def FinitePolarAtlas.area {p q : FiberEnd} {n : ℕ} (m : FinitePolarAtlas p q n) :=
  (∑i,(m.chart i).originalArea)+m.criticalArea

def FinitePolarAtlas.toSliced {p q : FiberEnd} {n : ℕ} (m : FinitePolarAtlas p q n) : SlicedPlateau p q where
  regularMass := fun θ=>∑i,(m.chart i).levelArea θ
  components := m.ordinaryFiber
  integrable := (integrable_finsetSum Finset.univ (fun i _=>(m.chart i).level_integrable)).intervalIntegrable
  criticalArea := m.criticalArea
  criticalNonnegative := m.critical_nonneg

theorem FinitePolarAtlas.physical_eq_sliced {p q : FiberEnd} {n : ℕ} (m : FinitePolarAtlas p q n) :
    m.area=m.toSliced.area := by
  unfold area SlicedPlateau.area toSliced; dsimp
  rw [intervalIntegral.integral_finsetSum (fun i _=>(m.chart i).level_integrable.intervalIntegrable)]
  congr 1; exact Finset.sum_congr rfl (fun i _=>original_area_on_circle _ (m.turn i))

theorem raw_atlas_sharp_bound {p q : FiberEnd} {n : ℕ} (m : FinitePolarAtlas p q n)
    (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1) {w : ℝ} (wp : 0<w) (width : q.scale-p.scale=2*w) :
    2*optimizedHalf w≤m.area/(2*π)-1/p.height-1/q.height := by
  rw [m.physical_eq_sliced]; exact unpaired_total_bound m.toSliced P Q wp width

theorem arbitrary_finite_atlas_limit {r R area : ℝ} (rp : 0<r) (sep : r<R) (raw : ℝ→ℝ)
    (charts : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃(n : ℕ) (m : FinitePolarAtlas (circularRim r δ) (circularRim R δ) n),m.area=raw δ)
    (finite : Tendsto (fun δ=>raw δ/(2*π)-(r+R)/δ) (𝓝[>] 0) (𝓝 area)) :
    2*optimizedHalf (boundaryWidth r R)≤area := by
  apply unpaired_fixed_round_limit rp sep raw _ finite
  filter_upwards [charts] with δ H; obtain ⟨_,m,e⟩ := H
  exact ⟨m.toSliced,m.physical_eq_sliced.symm.trans e⟩

#print axioms FinitePolarAtlas.physical_eq_sliced
#print axioms arbitrary_finite_atlas_limit
end AdS4CFT3.AnnularRT
