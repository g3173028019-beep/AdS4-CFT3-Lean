import AdS4CFT3.ThermalHairHomogeneousAdvancedUniqueness
import AdS4CFT3.ThermalHairHomogeneousDrivenPhysicalScalar
import AdS4CFT3.ThermalHairHomogeneousCanonicalJostData
import AdS4CFT3.ThermalHairHomogeneousBFNormalLimit

/-!
# Complete physical regular-advanced homogeneous source spectrum

The actual finite-hair Jost selected normalization spans all
regular advanced optical master waves by the homogeneous bilinear
Wronskian and true exterior initial-data uniqueness. Its strong
BF trace pair is unique and scales with that actual global
proportionality. Consequently the physical existence of a nonzero
regular advanced Dirichlet or fixed real Robin source-free mode
is equivalent to the actual selected scalar source denominator
vanishing. This bridges the selected analytic growth spectrum to
the whole physical regular-advanced master class, with no
missing arbitrary incoming solutions. Static nonzero thermal J
variations remain a different class, as proved separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_strong_BF_pair_unique {μ:ℝ} (mp:0<μ)
    {s:ℝ→ℝ} {ψ η:ℝ→ℂ} {α β A B:ℂ}
    (F:HomogeneousBFTrace μ s ψ η α β)
    (G:HomogeneousBFTrace μ s ψ η A B):
    α=A∧β=B:=by
  have e:=tendsto_nhds_unique (actual_homogeneous_BF_normal_limit mp F)
    (actual_homogeneous_BF_normal_limit mp G)
  refine ⟨e,?_⟩
  rw [e] at F
  exact tendsto_nhds_unique F.response G.response

theorem homogeneous_BF_trace_exterior_congr {R μ:ℝ} {s:ℝ→ℝ}
    {ψ η φ χ:ℝ→ℂ} {α β:ℂ}
    (F:HomogeneousBFTrace μ s ψ η α β)
    (E:∀r>R,ψ r=φ r∧η r=χ r):
    HomogeneousBFTrace μ s φ χ α β:=by
  constructor
  · apply F.response.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    unfold homogeneousBFValue
    rw [(E r hr).1]
  · apply F.normal.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    unfold homogeneousBFNormal homogeneousBFValue
    simp only [homogeneousBFValue,(E r hr).1,(E r hr).2]

structure ActualRegularHomogeneousMode (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z:ℂ)
    (ψ η:ℝ→ℂ) : Prop where
  optical : OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η
  advanced : ∃b c:ℝ→ℂ,∃bH cH:ℂ,HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH
  nonzero : ∃r>P.R,ψ r≠0

def actualRegularHomogeneousDirichletMode (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (z:ℂ):Prop:=
  ∃ψ η:ℝ→ℂ,∃β:ℂ,ActualRegularHomogeneousMode P τ z ψ η∧HomogeneousBFTrace P.mu P.s ψ η 0 β

def actualRegularHomogeneousRobinMode (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (κ:ℝ) (z:ℂ):Prop:=
  ∃ψ η:ℝ→ℂ,∃α:ℂ,ActualRegularHomogeneousMode P τ z ψ η∧
    HomogeneousBFTrace P.mu P.s ψ η α ((κ:ℂ)*α)

theorem ActualHomogeneousJostData.actual_regular_mode_proportional
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) {ψ η:ℝ→ℂ}
    (M:ActualRegularHomogeneousMode P τ z ψ η):
    ∃a:ℂ,a≠0∧∀r>P.R,ψ r=a*J.ψ z r∧η r=a*J.η z r:=by
  obtain ⟨b,c,bH,cH,A⟩:=M.advanced
  obtain ⟨H,D⟩:=J.physical_rows B T zp
  have E:=actual_homogeneous_regular_advanced_uniqueness B T
    (fun r hr=>by simpa only [one_div] using J.background.clock r hr) zp M.optical H A D
  let a:=bH/(P.R:ℂ)
  have ne:a≠0:=by
    intro e
    obtain ⟨r,hr,h⟩:=M.nonzero
    have q:ψ r=a*J.ψ z r:=(E r hr).1
    rw [e,zero_mul] at q
    exact h q
  exact ⟨a,ne,E⟩

theorem ActualHomogeneousJostData.actual_regular_BF_pair_proportional
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) {ψ η:ℝ→ℂ} {α β:ℂ}
    (M:ActualRegularHomogeneousMode P τ z ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η α β):
    ∃a:ℂ,a≠0∧α=a*J.α z∧β=a*J.β z:=by
  obtain ⟨a,ne,E⟩:=J.actual_regular_mode_proportional B T zp M
  have V:=actual_homogeneous_scale_BF_trace (J.physical_BF B T zp) a
  have Q:HomogeneousBFTrace P.mu P.s ψ η (a*J.α z) (a*J.β z):=
    homogeneous_BF_trace_exterior_congr V (fun r hr=>⟨(E r hr).1.symm,(E r hr).2.symm⟩)
  obtain ⟨h,k⟩:=homogeneous_strong_BF_pair_unique B.mupos BF Q
  exact ⟨a,ne,h,k⟩

theorem ActualHomogeneousJostData.actual_regular_Dirichlet_mode_iff
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    actualRegularHomogeneousDirichletMode P τ z↔J.α z=0:=by
  constructor
  · rintro ⟨ψ,η,β,M,BF⟩
    obtain ⟨a,ne,e,_⟩:=J.actual_regular_BF_pair_proportional B T zp M BF
    exact (mul_eq_zero.mp e.symm).resolve_left ne
  · intro e
    obtain ⟨H,A⟩:=J.physical_rows B T zp
    have BF:=J.physical_BF B T zp
    rw [e] at BF
    refine ⟨J.ψ z,J.η z,J.β z,⟨H,⟨J.b z,J.c z,P.R,J.cH z,A⟩,?_⟩,BF⟩
    exact homogeneous_normalized_nonzero A (Complex.ofReal_ne_zero.mpr T.radius.ne')

theorem ActualHomogeneousJostData.actual_regular_Robin_mode_iff
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) (κ:ℝ):
    actualRegularHomogeneousRobinMode P τ κ z↔actualRobinSource κ J.α J.β z=0:=by
  constructor
  · rintro ⟨ψ,η,α,M,BF⟩
    obtain ⟨a,ne,e,h⟩:=J.actual_regular_BF_pair_proportional B T zp M BF
    rw [e] at h
    unfold actualRobinSource
    exact (mul_eq_zero.mp (show a*((κ:ℂ)*J.α z-J.β z)=0 by linear_combination h)).resolve_left ne
  · intro e
    have h:J.β z=(κ:ℂ)*J.α z:=(sub_eq_zero.mp e).symm
    obtain ⟨H,A⟩:=J.physical_rows B T zp
    have BF:=J.physical_BF B T zp
    rw [h] at BF
    refine ⟨J.ψ z,J.η z,J.α z,⟨H,⟨J.b z,J.c z,P.R,J.cH z,A⟩,?_⟩,BF⟩
    exact homogeneous_normalized_nonzero A (Complex.ofReal_ne_zero.mpr T.radius.ne')

#print axioms ActualHomogeneousJostData.actual_regular_Dirichlet_mode_iff
#print axioms ActualHomogeneousJostData.actual_regular_Robin_mode_iff
end AdS4CFT3.Scalar.Thermal.Homogeneous
