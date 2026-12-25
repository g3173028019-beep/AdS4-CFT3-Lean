import AdS4CFT3.ThermalHairPolarWeylVisiblePoleOrder

/-!
# Exact one-sided divergence and interlacing signs of a visible Weyl pole

Positive residue means the physical anti-Herglotz response
goes from −∞ on the real left to +∞ on the real right of
a visible simple pole. This supplies the endpoint signs
needed for the exact real Robin counting theorem between
two visible Dirichlet poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex
open scoped Topology

theorem real_right_to_punctured_complex (a:ℝ):
    Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]a) (𝓝[≠](a:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (r:ℂ)≠(a:ℂ)
  intro e
  exact (show r≠a from ne_of_gt hr) (congrArg Complex.re e)

theorem real_left_to_punctured_complex (a:ℝ):
    Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[<]a) (𝓝[≠](a:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (r:ℂ)≠(a:ℂ)
  intro e
  exact (show r≠a from ne_of_lt hr) (congrArg Complex.re e)

theorem right_displacement_tendsto (a:ℝ):
    Tendsto (fun r:ℝ=>r-a) (𝓝[>]a) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have K:Continuous (fun r:ℝ=>r-a):=continuous_id.sub continuous_const
  have L:Tendsto (fun r:ℝ=>r-a) (𝓝 a) (𝓝 0):=by simpa only [sub_self] using K.tendsto a
  refine ⟨L.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change a<r at hr
  exact sub_pos.mpr hr

theorem left_displacement_tendsto (a:ℝ):
    Tendsto (fun r:ℝ=>r-a) (𝓝[<]a) (𝓝[<] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have K:Continuous (fun r:ℝ=>r-a):=continuous_id.sub continuous_const
  have L:Tendsto (fun r:ℝ=>r-a) (𝓝 a) (𝓝 0):=by simpa only [sub_self] using K.tendsto a
  refine ⟨L.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change r<a at hr
  exact sub_neg.mpr hr

theorem simple_positive_residue_weyl_sides {f g:ℂ→ℂ} {a:ℝ}
    (G:ContinuousAt g (a:ℂ)) (c:0<(g (a:ℂ)).re)
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))):
    Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[<]a) atBot:=by
  have GR:ContinuousAt (fun r:ℝ=>(g (r:ℂ)).re) a:=
    Complex.continuous_re.continuousAt.comp (G.comp Complex.continuous_ofReal.continuousAt)
  have eq(r:ℝ)(h:f (r:ℂ)=g (r:ℂ)/((r:ℂ)-(a:ℂ))):
      (f (r:ℂ)).re=(g (r:ℂ)).re*(r-a)⁻¹:=by
    rw [h,←Complex.ofReal_sub,div_eq_mul_inv,←Complex.ofReal_inv]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  constructor
  · have L:=GR.tendsto.mono_left (show 𝓝[>]a≤𝓝 a from nhdsWithin_le_nhds)
    have I:=tendsto_inv_nhdsGT_zero.comp (right_displacement_tendsto a)
    apply (L.pos_mul_atTop c I).congr'
    filter_upwards [(real_right_to_punctured_complex a).eventually factor] with r h
    exact (eq r h).symm
  · have L:=GR.tendsto.mono_left (show 𝓝[<]a≤𝓝 a from nhdsWithin_le_nhds)
    have I:=tendsto_inv_nhdsLT_zero.comp (left_displacement_tendsto a)
    apply (L.pos_mul_atBot c I).congr'
    filter_upwards [(real_left_to_punctured_complex a).eventually factor] with r h
    exact (eq r h).symm

theorem visible_weyl_pole_sides {f g:ℂ→ℂ} {a:ℝ} {k:ℕ}
    (kp:0<k) (G:ContinuousAt g (a:ℂ)) (gn:g (a:ℂ)≠0)
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))^k)
    (S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(f z).im≤0)
    (R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+(t:ℂ))).im=0):
    k=1 ∧ Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(f (r:ℂ)).re) (𝓝[<]a) atBot:=by
  obtain ⟨k1,c,real⟩:=visible_weyl_pole_simple_positive kp G gn factor S R
  refine ⟨k1,simple_positive_residue_weyl_sides G c ?_⟩
  simpa only [k1,pow_one] using factor

#print axioms visible_weyl_pole_sides
end AdS4CFT3.Scalar.Thermal.Polar
