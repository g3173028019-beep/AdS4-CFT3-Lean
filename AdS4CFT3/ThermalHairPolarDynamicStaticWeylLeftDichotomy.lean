import AdS4CFT3.ThermalHairPolarDynamicPhysicalStaticSpectrumGap
import AdS4CFT3.ThermalHairPolarDynamicRobinResponseRange
import AdS4CFT3.ThermalHairPolarDynamicActualWeylHighLimit

/-!
# True small-positive-frequency Weyl threshold is always finite or positive infinity

For a fixed physical finite-hair harmonic, the actual static canonical
incoming germ and offaxis flux give a genuine Dirichlet-free interval
immediately above zero. The physical Weyl susceptibility is strictly
decreasing on it. Therefore its one-sided static value either is
finite or diverges to positive infinity, even if the static source
determinant vanishes. No separate limit/nonresonance input is required.
If the entire growth axis is Dirichlet-free, the high-growth
susceptibility tends to negative infinity: the divergent-static case
then has exactly one genuine growing Robin mode for every finite real
coupling, and the finite case has exactly the previously derived
static threshold rule.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem strictly_decreasing_left_limit_dichotomy {f:ℝ→ℝ} {a b:ℝ}
    (ab:a<b) (H:StrictAntiOn f (Ioo a b)):
    (∃χ:ℝ,Tendsto f (𝓝[>]a) (𝓝 χ))∨Tendsto f (𝓝[>]a) atTop:=by
  let S:=f '' Ioo a b
  have ne:S.Nonempty:=by
    let r:ℝ:=(a+b)/2
    exact ⟨f r,r,⟨by dsimp [r];linarith,by dsimp [r];linarith⟩,rfl⟩
  by_cases bd:BddAbove S
  · let χ:=sSup S
    left
    refine ⟨χ,tendsto_order.2 ⟨?_,?_⟩⟩
    · intro y hy
      obtain ⟨x,⟨r,hr,rfl⟩,yx⟩:=exists_lt_of_lt_csSup ne hy
      filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
      exact yx.trans (H ⟨ht.1,ht.2.trans hr.2⟩ hr ht.2)
    · intro y hy
      filter_upwards [Ioo_mem_nhdsGT ab] with r hr
      exact (le_csSup bd (show f r∈S from ⟨r,hr,rfl⟩)).trans_lt hy
  · right
    apply tendsto_atTop.2
    intro y
    have h:∃x∈S,y<x:=by
      by_contra! neg
      exact bd ⟨y,neg⟩
    obtain ⟨x,⟨r,hr,rfl⟩,yx⟩:=h
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact (yx.trans (H ⟨ht.1,ht.2.trans hr.2⟩ hr ht.2)).le

theorem actual_static_Weyl_limit_dichotomy {P:PhysicalWeylProblem}
    (A:AnalyticIncomingSource P) (B:WeylBackground P)
    {ε:ℝ} (ep:0<ε)
    (free:∀r∈Ioo 0 ε,DirichletFree P (r:ℂ)):
    (∃χ:ℝ,Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) (𝓝 χ))∨
      Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) atTop:=by
  let W:=A.actual_weyl_band B le_rfl ep
    (fun r hr=>(A.dirichlet_free_iff B (show 0<(r:ℂ).re from hr.1)).mp (free r hr))
  exact strictly_decreasing_left_limit_dichotomy ep (W.strict_antitone B)

theorem actual_divergent_static_Weyl_unique_growth {P:PhysicalWeylProblem}
    (A:AnalyticIncomingSource P) (B:WeylBackground P)
    (free:∀r:ℝ,0<r→A.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (left:Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) atTop)
    (κ:ℝ):
    ∃! z:ℂ,0<z.re∧RealRobinMode P κ z:=by
  obtain ⟨r,rp,H⟩:=((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and
    (left.eventually (eventually_gt_atTop κ))).exists
  exact (A.actual_robin_growing_range B free bgQ κ).mpr ⟨r,rp,H⟩

#print axioms strictly_decreasing_left_limit_dichotomy
#print axioms actual_divergent_static_Weyl_unique_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

theorem actual_concrete_finite_or_divergent_static_susceptibility
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p):
    let A:=actual_global_analytic_physical_family T B clock field F
    (∃χ:ℝ,Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) (𝓝 χ))∨
      Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) atTop:=by
  let A:=actual_global_analytic_physical_family T B clock field F
  obtain ⟨ε,ep,H⟩:=actual_physical_static_spectral_gap T B clock field F 0
  exact actual_static_Weyl_limit_dichotomy A B ep (fun r hr=>
    (H (r:ℂ) hr.1 (by simpa [Complex.norm_real,abs_of_pos hr.1] using hr.2)).1)

theorem actual_concrete_dirichlet_free_threshold_dichotomy
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0))
    (free:∀r:ℝ,0<r→DirichletFree
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ (r:ℂ)):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let A:=actual_global_analytic_physical_family T B clock field F
    (∃χ:ℝ,Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) (𝓝 χ)∧
      ∀κ:ℝ,(∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<χ)∨
    (Tendsto (fun r:ℝ=>(A.response (r:ℂ)).re) (𝓝[>](0:ℝ)) atTop ∧
      ∀κ:ℝ,∃!z:ℂ,0<z.re∧RealRobinMode P κ z):=by
  let A:=actual_global_analytic_physical_family T B clock field F
  have D(r:ℝ)(rp:0<r):A.dirichletDet (r:ℂ)≠0:=
    (A.dirichlet_free_iff B (show 0<(r:ℂ).re from rp)).mp (free r rp)
  rcases actual_concrete_finite_or_divergent_static_susceptibility T B clock field F with ⟨χ,H⟩|H
  · exact Or.inl ⟨χ,H,fun κ=>A.actual_finite_hair_robin_threshold_dirichlet_free B D bgQ H⟩
  · exact Or.inr ⟨H,fun κ=>actual_divergent_static_Weyl_unique_growth A B D bgQ H κ⟩

#print axioms actual_concrete_finite_or_divergent_static_susceptibility
#print axioms actual_concrete_dirichlet_free_threshold_dichotomy
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
