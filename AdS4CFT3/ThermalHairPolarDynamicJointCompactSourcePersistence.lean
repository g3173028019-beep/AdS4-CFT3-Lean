import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Uniform nonvanishing of a true source determinant on a closed growth band

The eventual compact-neighborhood argument includes the static
frequency z=0; it cannot discard an emerging small positive
growth pole by assuming a pre-existing positive gap. If a
jointly continuous normalized two-source determinant is nonzero
at the bald background for every frequency in a compact real
band, then it is uniformly nonzero on that band for all nearby
backgrounds. Finitely many compact Laplace mode labels can be
handled simultaneously. This is the exact compact perturbation
principle needed after the physical uniform high-angle/growth
bounds and joint incoming-column continuity have been supplied.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set
open scoped Topology

theorem compact_source_nonvanishing_persists
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b:X} {K:Set Y} (KC:IsCompact K) {D:X×Y→ℂ}
    (C:∀y∈K,ContinuousAt D (b,y))
    (bald:∀y∈K,D (b,y)≠0):
    ∀ᶠ x in 𝓝 b,∀y∈K,D (x,y)≠0:=by
  apply KC.eventually_forall_of_forall_eventually
  intro y hy
  exact (C y hy).tendsto.eventually (isOpen_ne.mem_nhds (bald y hy))

theorem finite_compact_source_nonvanishing_persists
    {X Y ι:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b:X} {S:Set ι} (SF:S.Finite) {K:Set Y} (KC:IsCompact K)
    {D:ι→X×Y→ℂ}
    (C:∀i∈S,∀y∈K,ContinuousAt (D i) (b,y))
    (bald:∀i∈S,∀y∈K,D i (b,y)≠0):
    ∀ᶠ x in 𝓝 b,∀i∈S,∀y∈K,D i (x,y)≠0:=by
  classical
  let I:=SF.toFinset
  have each:∀i∈I,∀ᶠ x in 𝓝 b,∀y∈K,D i (x,y)≠0:=by
    intro i hi
    exact compact_source_nonvanishing_persists KC (C i (SF.mem_toFinset.mp hi)) (bald i (SF.mem_toFinset.mp hi))
  have all:∀ᶠ x in 𝓝 b,∀i∈I,∀y∈K,D i (x,y)≠0:=(eventually_all_finset I).mpr each
  filter_upwards [all] with x e
  intro i hi
  exact e i (SF.mem_toFinset.mpr hi)

theorem finite_compact_source_nonzero_growth_band
    {X ι:Type*} [TopologicalSpace X] {b:X} {S:Set ι} (SF:S.Finite)
    {Q:ℝ} (Qp:0≤Q) {D:ι→X×ℝ→ℂ}
    (C:∀i∈S,∀r∈Icc (0:ℝ) Q,ContinuousAt (D i) (b,r))
    (bald:∀i∈S,∀r∈Icc (0:ℝ) Q,D i (b,r)≠0):
    ∀ᶠ x in 𝓝 b, ∀ i ∈ S, ∀ (r : ℝ), (0 ≤ r) → (r ≤ Q) → D i (x,r) ≠ 0:=by
  filter_upwards [finite_compact_source_nonvanishing_persists SF isCompact_Icc C bald] with x h
  exact fun i hi r rp rq=>h i hi r ⟨rp,rq⟩

#print axioms compact_source_nonvanishing_persists
#print axioms finite_compact_source_nonzero_growth_band
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
