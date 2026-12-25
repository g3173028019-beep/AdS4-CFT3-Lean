import AdS4CFT3.ThermalHairPolarDynamicJointCompactSourcePersistence

/-! # Compact exclusion from a local atlas of true normalized physical source columns

The normalized joint horizon construction chooses one
short common moving slab near each reference frequency.
It need not supply a globally chosen determinant on
the entire compact growth band, nor prove transition
normalization between different local coordinate
choices. It suffices that at each reference frequency
one actual locally continuous determinant is nonzero
and captures every physical growing mode on its
neighboring domain. Finite compact harmonic labels
can then be covered simultaneously. This removes a
global selection assumption from the near-bald
spectral persistence argument, including its static
endpoint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter
open scoped Topology

theorem compact_local_physical_source_exclusion
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b:X} {K:Set Y} (KC:IsCompact K) (Mode:X×Y→Prop)
    (localSource:∀y∈K,∃D:X×Y→ℂ,ContinuousAt D (b,y)∧D (b,y)≠0∧
      ∀ᶠ w in 𝓝 (b,y),Mode w→D w=0):
    ∀ᶠ x in 𝓝 b,∀y∈K,¬Mode (x,y):=by
  apply KC.eventually_forall_of_forall_eventually
  intro y hy
  obtain ⟨D,C,ne,L⟩:=localSource y hy
  have N:∀ᶠ w in 𝓝 (b,y),D w≠0:=C.tendsto.eventually (isOpen_ne.mem_nhds ne)
  filter_upwards [L,N] with w h k
  exact fun W=>k (h W)

theorem finite_compact_local_physical_source_exclusion
    {X Y ι:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b:X} {S:Set ι} (SF:S.Finite) {K:Set Y} (KC:IsCompact K)
    (Mode:ι→X×Y→Prop)
    (localSource:∀i∈S,∀y∈K,∃D:X×Y→ℂ,ContinuousAt D (b,y)∧D (b,y)≠0∧
      ∀ᶠ w in 𝓝 (b,y),Mode i w→D w=0):
    ∀ᶠ x in 𝓝 b,∀i∈S,∀y∈K,¬Mode i (x,y):=by
  classical
  let I:=SF.toFinset
  have each:∀i∈I,∀ᶠ x in 𝓝 b,∀y∈K,¬Mode i (x,y):=
    fun i hi=>compact_local_physical_source_exclusion KC (Mode i) (localSource i (SF.mem_toFinset.mp hi))
  have all:∀ᶠ x in 𝓝 b,∀i∈I,∀y∈K,¬Mode i (x,y):=(eventually_all_finset I).mpr each
  exact all.mono fun x h i hi=>h i (SF.mem_toFinset.mpr hi)

theorem compact_local_physical_source_global_growth_exclusion
    {X ι:Type*} [TopologicalSpace X] {b:X}
    (eig:ι→ℝ) (Mode:ι→X×ℝ→Prop) {L Q:ℝ} (SF:{i|eig i≤L}.Finite)
    (cap:∀ᶠ x in 𝓝 b,∀i z,0<z→Mode i (x,z)→eig i≤L∧z≤Q)
    (localSource:∀i,eig i≤L→∀z∈Icc (0:ℝ) Q,∃D:X×ℝ→ℂ,ContinuousAt D (b,z)∧D (b,z)≠0∧
      ∀ᶠ w in 𝓝 (b,z),0<w.2→Mode i w→D w=0):
    ∀ᶠ x in 𝓝 b,∀i z,0<z→¬Mode i (x,z):=by
  let W:=fun i (p:X×ℝ)=>0<p.2∧Mode i p
  have G:=finite_compact_local_physical_source_exclusion SF isCompact_Icc W (by
    intro i hi y hy
    obtain ⟨D,C,ne,E⟩:=localSource i hi y hy
    exact ⟨D,C,ne,E.mono fun _ e h=>e h.1 h.2⟩)
  filter_upwards [cap,G] with x c g
  intro i z zp m
  obtain ⟨iL,zQ⟩:=c i z zp m
  exact g i iL z ⟨zp.le,zQ⟩ ⟨zp,m⟩

#print axioms compact_local_physical_source_exclusion
#print axioms finite_compact_local_physical_source_exclusion
#print axioms compact_local_physical_source_global_growth_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
