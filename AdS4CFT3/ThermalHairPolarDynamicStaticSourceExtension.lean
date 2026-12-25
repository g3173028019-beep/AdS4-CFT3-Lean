import AdS4CFT3.ThermalHairPolarDynamicFiniteGrowthSpectrum

/-!
# Genuine local static extension and finiteness of all positive roots

An analytic extension at zero, agreeing with the physical
characteristic determinant on a right half-neighborhood,
excludes accumulation at zero because the positive complex
quadrant supplies arbitrarily near nonzero witnesses. We
do not infer such an extension from analyticity on the
open growing half-plane, nor use an artificial zero at the
normalized singular z=0 chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem static_diagonal_probe_nonzero_germ {f e:ℂ→ℂ}
    (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (matchRight:∀ᶠ z:ℂ in 𝓝 0,0<z.re→f z=e z):
    ¬∀ᶠ z:ℂ in 𝓝 0,e z=0:=by
  intro H
  have cn:Continuous (fun t:ℝ=>(t:ℂ)*(1+Complex.I)):=by fun_prop
  have T:Tendsto (fun t:ℝ=>(t:ℂ)*(1+Complex.I)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero,zero_mul] using (cn.tendsto 0).mono_left nhdsWithin_le_nhds
  have ex:= (T.eventually (matchRight.and H)).and
    (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin)
  obtain ⟨t,⟨same,zero⟩,tp⟩:=ex.exists
  let z:ℂ:=(t:ℂ)*(1+Complex.I)
  have zr:0<z.re:=by change 0<((t:ℂ)*(1+Complex.I)).re;simp [Complex.mul_re,tp]
  have zi:z.im≠0:=by change ((t:ℂ)*(1+Complex.I)).im≠0;simp [Complex.mul_im,tp.ne']
  exact W z zr zi ((same zr).trans zero)

def patchStatic (f e:ℂ→ℂ) (z:ℂ):ℂ:=if 0<z.re then f z else e z

theorem patch_static_agrees_near_zero {f e:ℂ→ℂ}
    (matchRight:∀ᶠ z:ℂ in 𝓝 0,0<z.re→f z=e z):
    patchStatic f e =ᶠ[𝓝 0] e:=by
  filter_upwards [matchRight] with z h
  by_cases p:0<z.re <;> simp [patchStatic,p,h]

theorem patch_static_isolated {f e:ℂ→ℂ} (E:AnalyticAt ℂ e 0)
    (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (matchRight:∀ᶠ z:ℂ in 𝓝 0,0<z.re→f z=e z):
    ∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),patchStatic f e z≠0:=by
  have ne:=static_diagonal_probe_nonzero_germ W matchRight
  have iso:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),e z≠0:=by
    by_contra H
    have k:∃ᶠ z:ℂ in 𝓝[≠] (0:ℂ),e z=0:=H
    exact ne (E.frequently_zero_iff_eventually_zero.mp k)
  filter_upwards [iso,(patch_static_agrees_near_zero matchRight).filter_mono nhdsWithin_le_nhds]
    with z h eq
  rwa [eq]

theorem positive_isolated_with_static_extension {f e:ℂ→ℂ}
    (E:AnalyticAt ℂ e 0) (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (matchRight:∀ᶠ z:ℂ in 𝓝 0,0<z.re→f z=e z)
    (iso:∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠] z,f y≠0):
    ∀z:ℂ,0≤z.re→z.im=0→∀ᶠ y in 𝓝[≠] z,patchStatic f e y≠0:=by
  intro z zr zi
  rcases zr.eq_or_lt with eq|pos
  · have z0:z=0:=Complex.ext eq.symm zi
    rw [z0]
    exact patch_static_isolated E W matchRight
  · have h:∀ᶠ y:ℂ in 𝓝 z,0<y.re:=Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds pos)
    filter_upwards [iso z pos,h.filter_mono nhdsWithin_le_nhds] with y hn yp
    simpa [patchStatic,yp] using hn

theorem all_real_growth_finite_with_local_static_extension {f e:ℂ→ℂ} {C:ℝ}
    (c:0≤C) (E:AnalyticAt ℂ e 0)
    (W:∀z:ℂ,0<z.re→z.im≠0→f z≠0)
    (matchRight:∀ᶠ z:ℂ in 𝓝 0,0<z.re→f z=e z)
    (iso:∀z:ℂ,0<z.re→∀ᶠ y in 𝓝[≠] z,f y≠0)
    (high:∀r:ℝ,0<r→C<r^2→f (r:ℂ)≠0):
    {r:ℝ|0<r∧f (r:ℂ)=0}.Finite:=by
  have H:=positive_isolated_with_static_extension E W matchRight iso
  have J:∀z∈(fun r:ℝ=>(r:ℂ)) '' Icc 0 (C+1),
      ∀ᶠ y in 𝓝[≠] z,patchStatic f e y≠0:=by
    rintro z ⟨r,hr,rfl⟩
    exact H (r:ℂ) hr.1 (Complex.ofReal_im r)
  have fin:=real_growth_roots_finite_with_static_extension c J
    (fun r rp h=>by simpa [patchStatic,rp] using high r rp h)
  apply fin.subset
  intro r hr
  exact ⟨hr.1,by simpa [patchStatic,hr.1] using hr.2⟩

#print axioms all_real_growth_finite_with_local_static_extension
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
