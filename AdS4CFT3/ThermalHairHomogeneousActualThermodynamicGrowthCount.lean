import AdS4CFT3.ThermalHairHomogeneousActualStaticStateHessian
import AdS4CFT3.ThermalHairHomogeneousStaticFixedRadiusDynamicMatch
import AdS4CFT3.ThermalHairHomogeneousActualPhysicalCount

/-! # Fixed-entropy thermodynamic curvature and actual homogeneous growing mode count

The fixed-entropy scalar derivative is the true independent
static J=0 column, exactly the constrained nonstatic continuation
at zero Laplace parameter. Therefore its physical energy curvature
is N(κ−χ₀), where χ₀ is the selected static ratio β₀/α₀.
The actual homogeneous Robin instability count is exactly
the Dirichlet count plus one when that physical curvature
is negative. At a vanishing α₀, the state scalar coordinate
fails and each finite real κ contributes the extra root.
Positive thermodynamic signature alone cannot rule out
preexisting Dirichlet growing modes or inhomogeneous sectors.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)

theorem actual_fixed_entropy_alpha_zero_iff
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ):
    (M.realStateResponse A.k d₀ l p₀ κ vol G).αa=0↔A.α 0=0:=by
  have E:=(M.boundary.actual_fixed_radius_selected_BF A B T).1
  have ⟨ai,bi,_,_,_,_⟩:=M.actual_static_basis_real A B T
  change M.boundary.αa.re=0↔A.α 0=0
  constructor
  · intro h
    rw [←E]
    exact Complex.ext (by simpa using h) (by simpa using ai)
  · intro h
    rw [E,h]
    rfl

theorem actual_fixed_entropy_scalar_slope_static_Weyl
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (a0:A.α 0≠0):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    H.ja/H.αa=κ-(actualDirichletResponse A.α A.β 0).re:=by
  obtain ⟨ea,eb⟩:=M.boundary.actual_fixed_radius_selected_BF A B T
  obtain ⟨ai,bi,_,_,_,_⟩:=M.actual_static_basis_real A B T
  have ar:M.boundary.αa=(M.boundary.αa.re:ℂ):=Complex.ext (by simp) (by simpa using ai)
  have br:M.boundary.βa=(M.boundary.βa.re:ℂ):=Complex.ext (by simp) (by simpa using bi)
  have an:M.boundary.αa.re≠0:=by
    intro Z
    exact a0 ((M.actual_fixed_entropy_alpha_zero_iff A B T κ vol G).mp Z)
  change (M.boundary.robinScalar κ).re/M.boundary.αa.re=κ-(A.β 0/A.α 0).re
  rw [←ea,←eb]
  unfold StaticBoundaryMatrix.robinScalar
  rw [ar,br]
  simp only [Complex.ofReal_re,←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_div]
  field_simp [an] <;> ring

theorem actual_fixed_entropy_energy_curvature_static_Weyl
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (a0:A.α 0≠0):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    H.hαα=H.N*(κ-(actualDirichletResponse A.α A.β 0).re):=by
  dsimp only
  rw [RealStaticStateResponse.hαα,mul_div_assoc,M.actual_fixed_entropy_scalar_slope_static_Weyl A B T κ vol G a0]

theorem actual_Robin_growth_count_from_thermodynamic_curvature
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    ∃FD:(physicalHomogeneousDirichletGrowth P τ).Finite,
    ∃FR:(physicalHomogeneousRobinGrowth P τ κ).Finite,
      FR.toFinset.card=FD.toFinset.card+
        (if H.αa=0 then 1 else if H.hαα<0 then 1 else 0):=by
  classical
  let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
  have Np:0<H.N:=mul_pos B.gpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  obtain ⟨FD,FR,count⟩:=A.actual_exact_physical_Robin_growth_count B T κ
  refine ⟨FD,FR,?_⟩
  change FR.toFinset.card=FD.toFinset.card+(if H.αa=0 then 1 else if H.hαα<0 then 1 else 0)
  rw [count]
  by_cases a0:A.α 0=0
  · have h0:H.αa=0:=(M.actual_fixed_entropy_alpha_zero_iff A B T κ vol G).mpr a0
    simp [a0,h0]
  · have h0:H.αa≠0:=fun h=>a0 ((M.actual_fixed_entropy_alpha_zero_iff A B T κ vol G).mp h)
    have C:=M.actual_fixed_entropy_energy_curvature_static_Weyl A B T κ vol G a0
    change H.hαα=H.N*(κ-(actualDirichletResponse A.α A.β 0).re) at C
    have sign:H.hαα<0↔κ<(actualDirichletResponse A.α A.β 0).re:=by
      rw [C,mul_neg_iff]
      simp [Np,Np.not_gt]
    simp [a0,h0,sign]

theorem actual_positive_state_hessian_Dirichlet_free_no_Robin_growth
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (an:M.boundary.αa.re≠0)
    (pos:let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
      ∀s a:ℝ,s≠0∨a≠0→0<H.quadratic s a)
    (free:∀r:ℝ,0<r→A.α (r:ℂ)≠0):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode P τ κ z:=by
  let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
  have a0:A.α 0≠0:=fun e=>an ((M.actual_fixed_entropy_alpha_zero_iff A B T κ vol G).mpr e)
  have p:0<H.hαα:=by simpa [H,RealStaticStateResponse.quadratic] using pos 0 1 (Or.inr one_ne_zero)
  have Np:0<H.N:=mul_pos B.gpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  have C:=M.actual_fixed_entropy_energy_curvature_static_Weyl A B T κ vol G a0
  change H.hαα=H.N*(κ-(actualDirichletResponse A.α A.β 0).re) at C
  rw [C,mul_pos_iff] at p
  have K:(actualDirichletResponse A.α A.β 0).re<κ:=sub_pos.mp (p.resolve_right fun e=>Np.not_gt e.1).2
  exact A.actual_dirichlet_free_physical_Robin_no_growth B T free a0 K.le

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_Robin_growth_count_from_thermodynamic_curvature
#print axioms StaticMetricBasis.actual_positive_state_hessian_Dirichlet_free_no_Robin_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous
