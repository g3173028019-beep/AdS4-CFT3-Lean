import Mathlib

/-!
# Positive real growing source roots: no accumulation except at the static end

The physical source determinants are holomorphic on Re z>0
and have one verified nonzero witness. Hence their zeros are
isolated there. Combining this with the background-dependent
high-growth cutoff gives a finite number of real growing
frequencies on every interval [epsilon,infinity), epsilon>0.
A possible accumulation at z=0 is not excluded by this
argument and requires the genuine static analytic pencil.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem compact_isolated_source_zeros_finite {f:ℂ→ℂ} {K:Set ℂ}
    (hK:IsCompact K)
    (iso:∀z∈K,∀ᶠ y in 𝓝[≠]z,f y≠0):
    {z∈K|f z=0}.Finite:=by
  by_contra h
  have inf:{z∈K|f z=0}.Infinite:=h
  obtain ⟨z,hz,acc⟩:=inf.exists_accPt_of_subset_isCompact hK (sep_subset _ _)
  let S: Set ℂ:={y∈K|f y=0}
  have ne:(𝓝[S\{z}]z).NeBot:=accPt_principal_iff_nhdsWithin.mp acc
  have zero:∀ᶠ y in 𝓝[S\{z}]z,f y=0:=by
    filter_upwards [self_mem_nhdsWithin] with y h
    exact h.1.2
  have nonzero:∀ᶠ y in 𝓝[S\{z}]z,f y≠0:=
    (iso z hz).filter_mono (nhdsWithin_mono z (by intro y h;exact h.2))
  obtain ⟨y,a,b⟩:=(zero.and nonzero).exists
  exact b a

theorem growth_halfplane_isolated {f:ℂ→ℂ}
    (A:AnalyticOnNhd ℂ f {z:ℂ|0<z.re})
    {a:ℂ} (ha:0<a.re) (hn:f a≠0):
    ∀z:ℂ,0<z.re → ∀ᶠ y in 𝓝[≠]z,f y≠0:=by
  intro z hz
  by_contra H
  have q:∃ᶠ y in 𝓝[≠]z,f y=0:=H
  have e:=A.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected hz q
  exact hn (e ha)

theorem real_growth_roots_finite_away_zero {f:ℂ→ℂ} {C ε:ℝ}
    (c:0≤C) (ep:0<ε)
    (iso:∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠]z,f y≠0)
    (high:∀r:ℝ,0<r→C<r^2→f (r:ℂ)≠0):
    {r:ℝ|ε≤r ∧ f (r:ℂ)=0}.Finite:=by
  let B:=C+1
  let K:Set ℂ:=(fun r:ℝ=>(r:ℂ)) '' Icc ε B
  have Kc:IsCompact K:=isCompact_Icc.image Complex.continuous_ofReal
  have Kp:∀z∈K,0<z.re:=by
    rintro z ⟨r,h,rfl⟩;simp only [Complex.ofReal_re];exact ep.trans_le h.1
  have fin:=compact_isolated_source_zeros_finite Kc (fun z h=>iso z (Kp z h))
  apply Set.Finite.of_finite_image (f:=fun r:ℝ=>(r:ℂ)) _ Complex.ofReal_injective.injOn
  apply fin.subset
  rintro z ⟨r,hr,rfl⟩
  have pos:=ep.trans_le hr.1
  have rb:r≤B:=by
    by_contra! h
    have H:C<r^2:=by
      dsimp [B] at h
      nlinarith [mul_nonneg c c]
    exact high r pos H hr.2
  exact ⟨⟨r,⟨hr.1,rb⟩,rfl⟩,hr.2⟩

theorem analytic_growth_roots_finite_away_zero {f:ℂ→ℂ} {C ε:ℝ}
    (c:0≤C) (ep:0<ε)
    (A:AnalyticOnNhd ℂ f {z:ℂ|0<z.re})
    {a:ℂ} (ha:0<a.re) (hn:f a≠0)
    (high:∀r:ℝ,0<r→C<r^2→f (r:ℂ)≠0):
    {r:ℝ|ε≤r ∧ f (r:ℂ)=0}.Finite:=
  real_growth_roots_finite_away_zero c ep (growth_halfplane_isolated A ha hn) high

/-- If a physical source determinant extends analytically to a
neighborhood of the closed real band including the static
frequency and is nonzero there at one point, the same compact
argument also rules out accumulation at zero. This extra input
is not automatic from open-half-plane analyticity. -/
theorem real_growth_roots_finite_with_static_extension {f:ℂ→ℂ} {C:ℝ}
    (c:0≤C) (iso:∀z∈(fun r:ℝ=>(r:ℂ)) '' Icc 0 (C+1),∀ᶠ y in 𝓝[≠]z,f y≠0)
    (high:∀r:ℝ,0<r→C<r^2→f (r:ℂ)≠0):
    {r:ℝ|0<r ∧ f (r:ℂ)=0}.Finite:=by
  let K: Set ℂ:=(fun r:ℝ=>(r:ℂ)) '' Icc 0 (C+1)
  have F:=compact_isolated_source_zeros_finite (K:=K)
    (isCompact_Icc.image Complex.continuous_ofReal) iso
  apply Set.Finite.of_finite_image (f:=fun r:ℝ=>(r:ℂ)) _ Complex.ofReal_injective.injOn
  apply F.subset
  rintro z ⟨r,hr,rfl⟩
  have rb:r≤C+1:=by
    by_contra! h
    exact high r hr.1 (by nlinarith [mul_nonneg c c]) hr.2
  exact ⟨⟨r,⟨hr.1.le,rb⟩,rfl⟩,hr.2⟩

#print axioms analytic_growth_roots_finite_away_zero
#print axioms real_growth_roots_finite_with_static_extension
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
