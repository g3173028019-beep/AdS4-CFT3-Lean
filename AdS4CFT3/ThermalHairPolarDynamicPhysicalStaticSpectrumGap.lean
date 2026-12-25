import AdS4CFT3.ThermalHairPolarDynamicLocalStaticSpectrumPhysical

/-!
# Actual complete local growth-frequency gap from the true static canonical pencil

The genuinely constructed local canonical incoming
pencil at z=0 suffices for a strictly positive gap
in the growing half-plane, even when a static
characteristic determinant vanishes. Off-axis flux
ensures its analytic germ is not the identically
zero germ. Its punctured neighborhood is therefore
zero-free. This result needs no independently assumed
global analytic physical incoming family, no static
determinant nonsingularity, and no assumption of full
all-mode stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology
theorem physical_local_analytic_gap {G:ℂ→Prop} {e:ℂ→ℂ}
    (E:AnalyticAt ℂ e 0)
    (off:∀z:ℂ,0<z.re→z.im≠0→¬G z)
    (eq:∀ᶠ z:ℂ in 𝓝 0,0<z.re→(G z↔e z=0)):
    ∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→¬G z:=by
  classical
  let f:=fun z:ℂ=>if G z then (0:ℂ) else 1
  have W(z:ℂ)(zp:0<z.re)(zi:z.im≠0):f z≠0:=by
    simp [f,off z zp zi]
  have matchEq:∀ᶠ z:ℂ in 𝓝 (0:ℂ),0<z.re→(f z=0↔e z=0):=by
    filter_upwards [eq] with z h zp
    by_cases H:G z <;> simp [f,H,←h zp]
  have ne:=local_nonzero_growth_germ (f:=f) (a:=(0:ℝ)) le_rfl W
    (by simpa only [Complex.ofReal_zero] using matchEq)
  have iso:∀ᶠ z:ℂ in 𝓝[≠](0:ℂ),e z≠0:=by
    by_contra H
    have k:∃ᶠ z:ℂ in 𝓝[≠](0:ℂ),e z=0:=H
    exact ne (E.frequently_zero_iff_eventually_zero.mp k)
  have I:∀ᶠ z:ℂ in 𝓝 0,z≠0→e z≠0:=eventually_nhdsWithin_iff.mp iso
  obtain ⟨ε,ep,H⟩:=Metric.mem_nhds_iff.mp (I.and eq)
  refine ⟨ε,ep,?_⟩
  intro z zp small h
  have zn:z≠0:=by intro a;rw [a,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have b:z∈Metric.ball (0:ℂ) ε:=by simpa only [Metric.mem_ball,dist_zero_right] using small
  exact (H b).1 zn (((H b).2 zp).mp h)

namespace LocalCanonicalStaticPencil
variable {P:PhysicalWeylProblem} (L:LocalCanonicalStaticPencil P)

theorem dirichlet_free_matches_local (B:WeylBackground P):
    ∀ᶠ z:ℂ in 𝓝 0,0<z.re→(DirichletFree P z↔L.D z≠0):=by
  filter_upwards [L.physical] with z ev zp
  obtain ⟨S,m,a,b⟩:=ev zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have eq:S.dirichletDet=L.D z:=by unfold PhysicalIncomingBasis.dirichletDet D;rw [m,m,a,a]
  rw [←eq]
  exact S.dirichlet_free_iff B zn

include L in
theorem actual_local_Dirichlet_gap (B:WeylBackground P):
    ∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→DirichletFree P z:=by
  have off(z:ℂ)(zp:0<z.re)(zi:z.im≠0):¬(¬DirichletFree P z):=
    not_not.mpr (show DirichletFree P z from B.dirichlet_free_offaxis zp zi)
  have eq:∀ᶠ z:ℂ in 𝓝 0,0<z.re→(¬DirichletFree P z↔L.D z=0):=by
    filter_upwards [L.dirichlet_free_matches_local B] with z h zp
    simpa only [not_not] using not_congr (h zp)
  obtain ⟨ε,ep,H⟩:=physical_local_analytic_gap (G:=fun z=>¬DirichletFree P z) L.D_analytic off eq
  refine ⟨ε,ep,?_⟩
  intro z zp small
  exact @Classical.byContradiction (DirichletFree P z) (H z zp small)

include L in
theorem actual_local_Robin_gap (B:WeylBackground P) (κ:ℝ):
    ∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→¬RealRobinMode P κ z:=
  physical_local_analytic_gap (G:=fun z=>RealRobinMode P κ z) (L.robin_analytic κ)
    (fun z zp zi W=>zi (B.robin_growth_is_real zp W)) (L.robin_zero_matches_actual B κ)

end LocalCanonicalStaticPencil

theorem actual_physical_static_spectral_gap
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p) (κ:ℝ):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃ε:ℝ,0<ε∧∀z:ℂ,0<z.re→‖z‖<ε→(DirichletFree P z∧¬RealRobinMode P κ z):=by
  obtain ⟨L⟩:=actual_local_canonical_static_pencil T B clock field F
  obtain ⟨a,ap,A⟩:=L.actual_local_Dirichlet_gap B
  obtain ⟨b,bp,B₁⟩:=L.actual_local_Robin_gap B κ
  refine ⟨min a b,lt_min ap bp,?_⟩
  intro z zp small
  exact ⟨A z zp (small.trans_le (min_le_left a b)),B₁ z zp (small.trans_le (min_le_right a b))⟩

theorem actual_physical_complete_positive_growth_spectra_finite
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (C:AnalyticIncomingSource ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    {r:ℝ|0<r∧C.dirichletDet (r:ℂ)=0}.Finite ∧
    {r:ℝ|0<r∧RealRobinMode
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ κ (r:ℂ)}.Finite:=by
  obtain ⟨L⟩:=actual_local_canonical_static_pencil T B clock field F
  exact L.finite_physical_growth_spectra C B κ bgQ

#print axioms actual_physical_static_spectral_gap
#print axioms actual_physical_complete_positive_growth_spectra_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
