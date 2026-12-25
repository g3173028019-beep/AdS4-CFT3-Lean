import AdS4CFT3.ThermalHairShearRenormalizedBoundary
import Mathlib.Analysis.Calculus.LHopital

/-!
# Finite shear stress after subtracting the limiting (not running) source

The derivative of f⁻¹ controls the first correction to Ψ/f exactly.
This upgrades the canonical running-subtraction result into a true
strong boundary expansion Ψ=f j+π+o(1). In particular a source-free
mode is bounded at the AdS boundary, even though boundedness was never
imposed for the ingoing solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

lemma real_height_correction {f s y j : ℝ→ℝ} {u v : ℝ} (F : Tendsto f atTop atTop)
    (D : ∀ᶠ x in atTop,HasDerivAt f (s x) x) (N : ∀ᶠ x in atTop,s x≠0)
    (Y : Tendsto y atTop (𝓝 u)) (J : Tendsto j atTop (𝓝 v))
    (dy : ∀ᶠ x in atTop,HasDerivAt y (s x/(f x)^2*j x) x) :
    Tendsto (fun x=>f x*(y x-u)) atTop (𝓝 (-v)) := by
  have fp:=F.eventually (eventually_gt_atTop 0)
  have G:∀ᶠ x in atTop,HasDerivAt (fun t=>(f t)⁻¹) (-s x/(f x)^2) x:=by
    filter_upwards [D,fp] with x d h using d.inv h.ne'
  have n:∀ᶠ x in atTop,-s x/(f x)^2≠0:=by
    filter_upwards [N,fp] with x h p using div_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero 2 p.ne')
  have r:Tendsto (fun x=>s x/(f x)^2*j x/(-s x/(f x)^2)) atTop (𝓝 (-v)):=by
    apply J.neg.congr'; filter_upwards [N,fp] with x h p; field_simp [h,p.ne'] <;> ring
  have t:=HasDerivAt.lhopital_zero_atTop (dy.mono (fun x h=>h.sub_const u)) G n
    (by simpa using Y.sub_const u) (tendsto_inv_atTop_zero.comp F) r
  apply t.congr'; filter_upwards with x; simp [div_eq_mul_inv,mul_comm]

lemma complex_height_correction {f s : ℝ→ℝ} {y j : ℝ→ℂ} {u v : ℂ} (F : Tendsto f atTop atTop)
    (D : ∀ᶠ x in atTop,HasDerivAt f (s x) x) (N : ∀ᶠ x in atTop,s x≠0)
    (Y : Tendsto y atTop (𝓝 u)) (J : Tendsto j atTop (𝓝 v))
    (dy : ∀ᶠ x in atTop,HasDerivAt y (((s x/(f x)^2:ℝ):ℂ)*j x) x) :
    Tendsto (fun x=>(f x:ℂ)*(y x-u)) atTop (𝓝 (-v)) := by
  have re:∀ᶠ x in atTop,HasDerivAt (fun t=>(y t).re) (s x/(f x)^2*(j x).re) x:=by
    filter_upwards [dy] with x e
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x e
  have im:∀ᶠ x in atTop,HasDerivAt (fun t=>(y t).im) (s x/(f x)^2*(j x).im) x:=by
    filter_upwards [dy] with x e
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x e
  have cr:=real_height_correction F D N (Complex.continuous_re.continuousAt.tendsto.comp Y) (Complex.continuous_re.continuousAt.tendsto.comp J) re
  have ci:=real_height_correction F D N (Complex.continuous_im.continuousAt.tendsto.comp Y) (Complex.continuous_im.continuousAt.tendsto.comp J) im
  have both:=(Complex.continuous_ofReal.continuousAt.tendsto.comp cr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ci).mul_const Complex.I)
  have eq:((-v.re:ℝ):ℂ)+((-v.im:ℝ):ℂ)*Complex.I= -v:=by apply Complex.ext <;> simp
  rw [eq] at both; apply both.congr'
  filter_upwards with x
  change ((f x*((y x).re-u.re):ℝ):ℂ)+((f x*((y x).im-u.im):ℝ):ℂ)*Complex.I=_
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

variable {R q : ℝ} {D S : ℝ→ℝ} {ψ : ℝ→ℂ} {z : ℂ}

theorem Master.strong_boundary (H : Master R q z D S ψ) (G : AdSEnd R D S) :
    Tendsto (fun r=>ψ r-(height R S r:ℂ)*boundarySource R S ψ) atTop (𝓝 (boundaryMomentum R S ψ)) := by
  obtain ⟨d,hd,T⟩:=G.transfer H
  obtain ⟨y,j⟩:=T.limits
  obtain ⟨_,top⟩:=height_boundary G.radius G.speed G.positive G.unit
  have F:∀ᶠ r in atTop,HasDerivAt (height R S) (shearP S r)⁻¹ r:=
    (eventually_gt_atTop R).mono (fun _ p=>height_jet G.radius G.speed G.positive p)
  have n:∀ᶠ r in atTop,(shearP S r)⁻¹≠0:=(eventually_gt_atTop R).mono
    (fun _ h=>inv_ne_zero (shearP_pos G.radius G.positive h).ne')
  have dY:∀ᶠ r in atTop,HasDerivAt (Y R S ψ)
      ((((shearP S r)⁻¹/(height R S r)^2:ℝ):ℂ)*J R S ψ r) r:=by
    filter_upwards [eventually_gt_atTop d] with r e
    apply (T.left r e).congr_deriv
    unfold alphaUV; push_cast; simp [div_eq_mul_inv,mul_comm]
  have correction:=complex_height_correction top F n y j dY
  apply correction.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with r h
  let u:=boundarySource R S ψ
  change (height R S r:ℂ)*(ψ r/(height R S r:ℂ)-u)=ψ r-(height R S r:ℂ)*u
  field_simp [Complex.ofReal_ne_zero.mpr (show 0<height R S r from h).ne'] <;> ring

theorem Master.source_free_finite (H : Master R q z D S ψ) (G : AdSEnd R D S) (s : boundarySource R S ψ=0) :
    Tendsto ψ atTop (𝓝 (boundaryMomentum R S ψ)) := by
  simpa only [s,mul_zero,sub_zero] using H.strong_boundary G

#print axioms Master.strong_boundary
end AdS4CFT3.Scalar.Thermal.Shear
