import AdS4CFT3.ThermalHairHomogeneousActualStaticGap
import AdS4CFT3.ThermalHairHomogeneousActualRobinHighGrowth
import AdS4CFT3.ThermalHairHomogeneousIsolatedGrowthCompact

/-!
# The entire genuine homogeneous growing Dirichlet/Robin spectrum is finite

The actual normalized homogeneous finite-hair Jost family is holomorphic
in Re z>0 with true strong BF sources. Exact physical current excludes
nonreal growth; true deformed-potential/Riccati bounds exclude arbitrary
large growth. The actual static/growing cross-Wronskian gap handles
both nonzero and zero static selected source. In particular no additional
analytic extension through zero or nonzero static determinant is assumed.

Combining the checked isolated-zero theorem on the Laplace half-plane
with these physical bounds proves that both positive real Dirichlet and
fixed real Robin spectra are finite and separated from zero. This
does not assert that the finite spectra are empty, and the independent
static homogeneous thermal variation remains separate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_complete_finite_growth_spectra
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    (homogeneousDirichletGrowth J.α).Finite∧(homogeneousRobinGrowth κ J.α J.β).Finite∧
      ∃e b:ℝ,0<e∧0<b∧∀z∈(homogeneousDirichletGrowth J.α)∪(homogeneousRobinGrowth κ J.α J.β),
        z.im=0∧e≤z.re∧z.re<b:=by
  obtain ⟨eD,eDp,gD⟩:=J.actual_Dirichlet_positive_growth_gap B T
  obtain ⟨eR,eRp,gR⟩:=J.actual_Robin_positive_growth_gap B T κ
  let F:=J.response B T
  obtain ⟨b,bp,H⟩:=actual_homogeneous_all_growth_bounded B T F κ
  let e:=min eD eR
  have ep:0<e:=lt_min eDp eRp
  have range(z:ℂ)(zp:z∈openLaplace)(source:J.α z=0∨actualRobinSource κ J.α J.β z=0):
      z.im=0∧e≤z.re∧z.re<b:=by
    obtain ⟨im,hi⟩:=H z zp source
    have eq:z=(z.re:ℂ):=by apply Complex.ext <;> simp [im]
    have re:0<z.re:=zp
    refine ⟨im,?_,hi⟩
    by_contra! low
    rcases source with d|r
    · have q:=gD z.re re (low.trans_le (min_le_left _ _))
      rw [←eq] at q
      exact q d
    · have q:=gR z.re re (low.trans_le (min_le_right _ _))
      rw [←eq] at q
      exact q r
  have witness:(1+Complex.I:ℂ)∈closedLaplace:=by change 0≤(1+Complex.I:ℂ).re;simp
  have zi:(1+Complex.I:ℂ).im≠0:=by simp
  obtain ⟨d0,r0⟩:=F.no_nonreal_growth _ witness zi
  have d: (homogeneousDirichletGrowth J.α).Finite:=
    actual_real_positive_growth_set_finite ep bp
      (fun z hz=>(J.BF_analytic B T hz).1) d0
      (fun z zp h=>range z zp (Or.inl h))
  have r:(homogeneousRobinGrowth κ J.α J.β).Finite:=
    actual_real_positive_growth_set_finite ep bp
      (fun z hz=>(analyticAt_const.mul (J.BF_analytic B T hz).1).sub (J.BF_analytic B T hz).2)
      (r0 κ) (fun z zp h=>range z zp (Or.inr h))
  refine ⟨d,r,e,b,ep,bp,?_⟩
  intro z hz
  rcases hz with d|r
  · exact range z d.1 (Or.inl d.2)
  · exact range z r.1 (Or.inr r.2)

#print axioms ActualHomogeneousJostData.actual_complete_finite_growth_spectra
end AdS4CFT3.Scalar.Thermal.Homogeneous
