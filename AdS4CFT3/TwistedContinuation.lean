import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

/-!
# Global continuation of a regular zero branch
An implicit-function branch in an open chamber cannot terminate at an interior
parameter if every converging parameter sequence with roots admits a subsequence
whose states converge inside the chamber. This separates the physical no-escape
estimates from the topological continuation argument.
-/

namespace AdS4CFT3.TwistedContinuation
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Interval := Icc (0 : ℝ) 1

def Root (F : ℝ × E → E) (U : Set E) (t : Interval) (x : E) : Prop :=
  x ∈ U ∧ F ((t : ℝ), x) = 0

/-- An actual implicit branch remains in the open chamber near its base point. -/
theorem local_persistence (F : ℝ × E → E) (U : Set E) (hU : IsOpen U)
    (t : Interval) (x : E) (hx : Root F U t x)
    (D : ℝ × E →L[ℝ] E) (hD : HasStrictFDerivAt F D ((t : ℝ), x))
    (hInv : (D.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible) :
    ∀ᶠ s : Interval in 𝓝 t, ∃ y, Root F U s y := by
  have hψ := hD.tendsto_implicitFunctionOfProdDomain hInv
  have hmem : ∀ᶠ s : ℝ in 𝓝 (t : ℝ),
      hD.implicitFunctionOfProdDomain hInv s ∈ U :=
    hψ.eventually (hU.mem_nhds hx.1)
  have heq := hD.eventually_apply_implicitFunctionOfProdDomain hInv
  have hreal : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), ∃ y ∈ U, F (s, y) = 0 := by
    filter_upwards [hmem, heq] with s hs h
    exact ⟨_, hs, h.trans hx.2⟩
  have hsub := continuous_subtypeVal.continuousAt (x := t)
  simpa only [Root] using hsub.tendsto.eventually hreal

/-- Sequence-level no escape gives the closedness of the set of parameters
supporting roots, without imposing compactness on the whole ambient space. -/
theorem closed_fibers (F : ℝ × E → E) (U : Set E)
    (hcont : ∀ (t : Interval) (x : E), x ∈ U → ContinuousAt F ((t : ℝ), x))
    (hcompact : ∀ (t : ℕ → Interval) (s : Interval) (x : ℕ → E),
      Tendsto t atTop (𝓝 s) → (∀ n, Root F U (t n) (x n)) →
      ∃ y ∈ U, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y)) :
    IsClosed {t : Interval | ∃ x, Root F U t x} := by
  apply IsSeqClosed.isClosed
  intro t s hts hlim
  choose x hx using hts
  obtain ⟨y, hy, φ, hφ, hyLim⟩ := hcompact t s x hlim hx
  have htLim : Tendsto (fun n => ((t (φ n) : Interval) : ℝ)) atTop (𝓝 (s : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop)
  have hp : Tendsto (fun n => (((t (φ n) : Interval) : ℝ), x (φ n))) atTop
      (𝓝 ((s : ℝ), y)) := htLim.prodMk_nhds hyLim
  have hF : Tendsto (fun n => F (((t (φ n) : Interval) : ℝ), x (φ n))) atTop
      (𝓝 (F ((s : ℝ), y))) := (hcont s y hy).tendsto.comp hp
  have hz : (fun n => F (((t (φ n) : Interval) : ℝ), x (φ n))) = fun _ => (0 : E) := by
    funext n
    exact (hx (φ n)).2
  rw [hz] at hF
  exact ⟨y, hy, tendsto_nhds_unique hF tendsto_const_nhds⟩

/-- General continuation in an arbitrary state chart. At parameter zero,
the given starting root replaces the need for any compactness estimate. -/
theorem propagate_from_zero {X : Type*} (P : Interval → X → Prop)
    (hstart : ∃ x, P ⟨0, le_rfl, zero_le_one⟩ x)
    (hopen : ∀ (t : Interval) (x : X), P t x →
      ∀ᶠ s in 𝓝 t, ∃ y, P s y)
    (hclosed : ∀ (t : ℕ → Interval) (s : Interval) (x : ℕ → X),
      0 < (s : ℝ) → Tendsto t atTop (𝓝 s) → (∀ n, P (t n) (x n)) →
      ∃ y, P s y) :
    ∀ t : Interval, ∃ x, P t x := by
  let S : Set Interval := {t | ∃ x, P t x}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x, hx⟩
    exact hopen t x hx
  have hc : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro t s hts hlim
    by_cases hs : 0 < (s : ℝ)
    · choose x hx using hts
      exact hclosed t s x hs hlim hx
    · have hs0 : s = ⟨0, le_rfl, zero_le_one⟩ := by
        apply Subtype.ext
        exact le_antisymm (le_of_not_gt hs) s.property.1
      rw [hs0]
      exact hstart
  haveI : PreconnectedSpace Interval :=
    isPreconnected_iff_preconnectedSpace.mp
      (isConnected_Icc (show (0:ℝ) ≤ 1 by norm_num)).isPreconnected
  rcases isClopen_iff.mp ⟨hc, ho⟩ with hempty | hfull
  · have h : (⟨0, le_rfl, zero_le_one⟩ : Interval) ∈ S := hstart
    rw [hempty] at h
    exact False.elim h
  · intro t
    have ht : t ∈ S := by rw [hfull]; trivial
    exact ht

/-- Existence at one parameter propagates across the entire unit interval. -/
theorem exists_everywhere (F : ℝ × E → E) (U : Set E) (hU : IsOpen U)
    (hcont : ∀ (t : Interval) (x : E), x ∈ U → ContinuousAt F ((t : ℝ), x))
    (hreg : ∀ (t : Interval) (x : E), Root F U t x →
      ∃ D : ℝ × E →L[ℝ] E, HasStrictFDerivAt F D ((t : ℝ), x) ∧
        (D.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible)
    (hcompact : ∀ (t : ℕ → Interval) (s : Interval) (x : ℕ → E),
      Tendsto t atTop (𝓝 s) → (∀ n, Root F U (t n) (x n)) →
      ∃ y ∈ U, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y))
    (hstart : ∃ t : Interval, ∃ x, Root F U t x) :
    ∀ t : Interval, ∃ x, Root F U t x := by
  let S : Set Interval := {t | ∃ x, Root F U t x}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x, hx⟩
    obtain ⟨D, hD, hInv⟩ := hreg t x hx
    exact local_persistence F U hU t x hx D hD hInv
  have hc : IsClosed S := closed_fibers F U hcont hcompact
  haveI : PreconnectedSpace Interval :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc (show (0:ℝ) ≤ 1 by norm_num)).isPreconnected
  rcases isClopen_iff.mp ⟨hc, ho⟩ with hempty | hfull
  · obtain ⟨t, x, hx⟩ := hstart
    have : t ∈ S := ⟨x, hx⟩
    rw [hempty] at this
    exact False.elim this
  · intro t
    have ht : t ∈ S := by rw [hfull]; trivial
    exact ht

#print axioms propagate_from_zero
#print axioms exists_everywhere

end AdS4CFT3.TwistedContinuation
