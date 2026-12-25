import AdS4CFT3.ThermalHairPolarDynamicFamilyActualRobinPotentialBound
import AdS4CFT3.ThermalHairPolarDynamicActualRobinSuppliedGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicFamilyActualHighAngularCap

/-! # True common compact angular and growth-frequency cap across a family

The genuine joint normalized Robin potential bounds yield
one C for each fixed positive angular eigenvalue on a whole
background neighborhood. The actual original five-field
energy proof excludes all real z²>C and the actual complex
flux excludes off-axis growth. Combine the finite compact
low-angle sublevel with a uniform high-angle exclusion to
obtain one closed growth-frequency band for every nearby
background. This removes the previously problematic
background-dependent spectral cutoff in the actual
joint-source stability theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter Complex
open scoped Topology

theorem moving_actual_robin_growth_family_cutoff
    {X:Type*} [TopologicalSpace X] {b:X} {P:X→PhysicalWeylProblem} {lam μ κ a g:ℝ}
    (gp:0<g) (J:MovingRobinJointBounds b P lam μ κ a)
    (B:∀x,WeylBackground ((P x).withHarmonic lam))
    (ge:∀ᶠ x in 𝓝 b,(P x).g=g)
    (rad:∀ᶠ x in 𝓝 b,(P x).R<a∧(P x).mu=μ)
    (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (bgQ:∀x,Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates (P x).d (P x).s (P x).Z
      (P x).p (P x).b (P x).M (P x).g lam r 4)) atTop (𝓝 0)):
    ∃C:ℝ,0≤C∧∀ᶠ x in 𝓝 b,∀z:ℂ,0<z.re→C<z.re^2→
      ¬RealRobinMode ((P x).withHarmonic lam) κ z:=by
  obtain ⟨C,Cp,V⟩:=moving_actual_robin_uniform_potential_lower gp J B ge
  refine ⟨C,Cp,?_⟩
  filter_upwards [V,rad] with x matrix ⟨ra,μeq⟩
  intro z zr high wmode
  let Q:=(P x).withHarmonic lam
  let B0:=B x
  have zi:z.im=0:=B0.full_growth_real zr wmode
  have e:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  rw [←e] at wmode
  obtain ⟨α,w,W,nonzero⟩:=wmode
  have BF:∃β:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift Q.s) w β ((κ:ℂ)*β):=by
    refine ⟨α,?_⟩
    have mu:Q.mu=μ:=μeq
    rw [←mu]
    exact W.BF
  have zero:=actual_real_robin_no_growth_above_supplied_comparison B0.jets B0.geom B0.smooth B0.gpos B0.lampos
    B0.exterior B0.lapse B0.ell B0.metricInfinity B0.gradientRate (bgQ x) mp ra cut matrix zr high
    W.onShell W.incoming W.metric BF
  obtain ⟨r,hr,h⟩:=nonzero
  exact h (zero r hr)

theorem actual_compact_family_joint_growth_cap
    {X ι:Type*} [TopologicalSpace X] {b:X}
    (K:CompactHarmonicSpectrum ι) (P:X→PhysicalWeylProblem)
    (B:∀x i,WeylBackground ((P x).withHarmonic (K.eigenvalue i)))
    {μ κ a g L:ℝ} (gp:0<g) (mp:0<μ)
    (ge:∀ᶠ x in 𝓝 b,(P x).g=g)
    (rad:∀ᶠ x in 𝓝 b,(P x).R<a∧(P x).mu=μ)
    (cut:∀r≥a,0<robinEll μ κ r)
    (bgQ:∀x i,Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates (P x).d (P x).s (P x).Z
      (P x).p (P x).b (P x).M (P x).g (K.eigenvalue i) r 4)) atTop (𝓝 0))
    (high:∀ᶠ x in 𝓝 b,∀i,L<K.eigenvalue i→∀z:ℂ,0<z.re→¬RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) κ z)
    (J:∀i,K.eigenvalue i≤L→MovingRobinJointBounds b P (K.eigenvalue i) μ κ a):
    ∃Q:ℝ,0≤Q∧∀ᶠ x in 𝓝 b,∀i z,0<z.re→
      RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) κ z→K.eigenvalue i≤L∧z.re≤Q:=by
  classical
  let S:=(K.finiteSublevel L).toFinset
  have each:∀i∈S,∃ C:ℝ,0≤C∧∀ᶠ x in 𝓝 b,∀z:ℂ,0<z.re→C<z.re^2→
      ¬RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) κ z:=by
    intro i hi
    have lo:K.eigenvalue i≤L:=(K.finiteSublevel L).mem_toFinset.mp hi
    exact moving_actual_robin_growth_family_cutoff gp (J i lo) (fun x=>B x i) ge rad mp cut (fun x=>bgQ x i)
  choose C Cp Cnear using each
  let Q:=∑ i ∈ S.attach,C i i.property
  have Qp:0≤Q:=Finset.sum_nonneg (fun i _=>Cp i i.property)
  have E:∀ᶠ x in 𝓝 b,∀i∈S.attach,∀z:ℂ,0<z.re→C i i.property<z.re^2→
      ¬RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) κ z:=
    (eventually_all_finset S.attach).mpr (fun i _=>Cnear i i.property)
  refine ⟨Q+1,by linarith,?_⟩
  filter_upwards [E,high] with x e h
  intro i z zp W
  have lo:K.eigenvalue i≤L:=le_of_not_gt (fun a=>h i a z zp W)
  have iS:i∈S:=(K.finiteSublevel L).mem_toFinset.mpr lo
  let j:{x // x∈S}:=⟨i,iS⟩
  have jS:j∈S.attach:=Finset.mem_attach _
  have Cb:C j j.property≤Q:=Finset.single_le_sum (fun k _=>Cp k k.property) jS
  have r2:z.re^2≤C i iS:=le_of_not_gt (fun big=>e j jS z zp big W)
  exact ⟨lo,by nlinarith [r2,Cb,sq_nonneg (z.re-1)]⟩

#print axioms moving_actual_robin_growth_family_cutoff
#print axioms actual_compact_family_joint_growth_cap
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
