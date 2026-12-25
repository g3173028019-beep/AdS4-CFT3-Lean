import AdS4CFT3.ThermalHairHomogeneousActualRobinSpectralCount
import AdS4CFT3.ThermalHairHomogeneousCompleteActualGrowth

/-!
# Canonical exact physical homogeneous growth-frequency count

The actual finite spectra in the open Laplace half-plane
are purely real. Projection to Re z is injective on them,
so the cardinalities of physical complex-frequency mode
sets agree with their real positive growth finsets.
The physical source-root equivalences and the exact Robin
interlacing count then give the genuine count:
N_R=N_D+1_{κ<χ₀} at a finite selected static susceptibility,
and N_R=N_D+1 if the selected static Dirichlet source vanishes.
No arbitrary finite enumeration, dark-root input or global
incoming existence assumption is imposed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem finite_real_axis_frequencies_project_readout
    {S:Set ℂ} (F:S.Finite) (real:∀z∈S,z.im=0):
    ∃D:Finset ℝ,D.card=F.toFinset.card∧∀r:ℝ,r∈D↔(r:ℂ)∈S:=by
  classical
  let D:=F.toFinset.image Complex.re
  have inj:Set.InjOn Complex.re S:=by
    intro x hx y hy e
    exact Complex.ext e ((real x hx).trans (real y hy).symm)
  have card:D.card=F.toFinset.card:=Finset.card_image_of_injOn (by
    intro x hx y hy e
    exact inj (F.mem_toFinset.mp hx) (F.mem_toFinset.mp hy) e)
  refine ⟨D,card,?_⟩
  intro r
  unfold D
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,e⟩
    have zs:=F.mem_toFinset.mp hz
    have eq:z=(r:ℂ):=Complex.ext e (by simpa only [Complex.ofReal_im] using real z zs)
    exact eq ▸ zs
  · intro h
    exact ⟨(r:ℂ),F.mem_toFinset.mpr h,Complex.ofReal_re r⟩

theorem ActualHomogeneousJostData.actual_physical_growth_finsets
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    ∃FD:(physicalHomogeneousDirichletGrowth P τ).Finite,
    ∃FR:(physicalHomogeneousRobinGrowth P τ κ).Finite,
    ∃D R:Finset ℝ,
      D.card=FD.toFinset.card∧R.card=FR.toFinset.card∧
      (∀r:ℝ,r∈D↔0<r∧J.α (r:ℂ)=0)∧
      (∀r:ℝ,r∈R↔0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0):=by
  obtain ⟨D0,R0,e,b,ep,bp,H⟩:=J.actual_complete_finite_growth_spectra B T κ
  obtain ⟨eqD,eqR⟩:=J.complete_physical_growth_source_sets B T κ
  have FD:(physicalHomogeneousDirichletGrowth P τ).Finite:=eqD.symm ▸ D0
  have FR:(physicalHomogeneousRobinGrowth P τ κ).Finite:=eqR.symm ▸ R0
  have realD:∀z∈physicalHomogeneousDirichletGrowth P τ,z.im=0:=by
    intro z hz
    rw [eqD] at hz
    exact (H z (Or.inl hz)).1
  have realR:∀z∈physicalHomogeneousRobinGrowth P τ κ,z.im=0:=by
    intro z hz
    rw [eqR] at hz
    exact (H z (Or.inr hz)).1
  obtain ⟨D,cD,readD⟩:=finite_real_axis_frequencies_project_readout FD realD
  obtain ⟨R,cR,readR⟩:=finite_real_axis_frequencies_project_readout FR realR
  refine ⟨FD,FR,D,R,cD,cR,?_,?_⟩
  · intro r
    rw [readD,eqD]
    rfl
  · intro r
    rw [readR,eqR]
    rfl

theorem ActualHomogeneousJostData.actual_exact_physical_Robin_growth_count
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    ∃FD:(physicalHomogeneousDirichletGrowth P τ).Finite,
    ∃FR:(physicalHomogeneousRobinGrowth P τ κ).Finite,
      FR.toFinset.card=FD.toFinset.card+
      (if J.α 0=0 then 1 else if κ<(actualDirichletResponse J.α J.β 0).re then 1 else 0):=by
  classical
  obtain ⟨FD,FR,D,R,cD,cR,readD,readR⟩:=J.actual_physical_growth_finsets B T κ
  refine ⟨FD,FR,?_⟩
  rw [←cD,←cR]
  by_cases a0:J.α 0=0
  · rw [if_pos a0]
    exact J.actual_divergent_static_Robin_spectral_count B T D R readD readR a0
  · rw [if_neg a0]
    exact J.actual_finite_real_Robin_spectral_count B T D R readD readR a0

#print axioms ActualHomogeneousJostData.actual_exact_physical_Robin_growth_count
end AdS4CFT3.Scalar.Thermal.Homogeneous
