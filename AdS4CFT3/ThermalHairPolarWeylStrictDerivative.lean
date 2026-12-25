import AdS4CFT3.ThermalHairPolarWeylVisiblePoleOrder
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Strict local derivative and simple Robin crossing of an anti-Herglotz Weyl function

Strict monotonicity alone does not rule out a multiple root.
At a real ordinary point a form the anti-Herglotz function
−1/(f−f(a)). Its full upper-half-plane sign forces the
visible pole of this reciprocal to be simple with positive
real residue. Thus the first nonzero analytic order of
f−f(a) is exactly one and the original derivative strictly
negative. This uses the physical imaginary sign, not a
postulated derivative inequality or numerical slope.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex
open scoped Topology

theorem negative_inverse_preserves_imaginary_sign (x:ℂ) (h:x.im≤0):
    (-x⁻¹).im≤0:=by
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg _)

theorem analytic_antiHerglotz_strict_derivative {f:ℂ→ℂ} {a:ℝ}
    (A:AnalyticAt ℂ f (a:ℂ)) (reality:(f (a:ℂ)).im=0)
    (sign:∀ᶠ z:ℂ in 𝓝[≠](a:ℂ),0<z.im→(f z).im≤0)
    (upper:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+Complex.I*(t:ℂ))).im<0)
    (real:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+(t:ℂ))).im=0):
    (deriv f (a:ℂ)).re<0:=by
  let F:=fun z=>f z-f (a:ℂ)
  have analytic:AnalyticAt ℂ F (a:ℂ):=A.sub analyticAt_const
  have nz:¬∀ᶠ z in 𝓝 (a:ℂ),F z=0:=by
    intro H
    have T: Tendsto (fun t:ℝ=>(a:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=
      (approach_ray_punctured a Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
    obtain ⟨t,h,j⟩:=((T.eventually H).and upper).exists
    have eq:=sub_eq_zero.mp h
    rw [eq,reality] at j
    exact lt_irrefl _ j
  obtain ⟨n,g,G,gn,eq⟩:=analytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nz
  have pos:0<n:=by
    have E:=eq.self_of_nhds
    change f (a:ℂ)-f (a:ℂ)=((a:ℂ)-(a:ℂ))^n•g (a:ℂ) at E
    by_contra! h
    have n0:n=0:=Nat.eq_zero_of_le_zero h
    simp [n0] at E
    exact gn E.symm
  let q:=fun z=>-(F z)⁻¹
  let p:=fun z=>-(g z)⁻¹
  have Q:ContinuousAt p (a:ℂ):=(G.continuousAt.inv₀ gn).neg
  have pn:p (a:ℂ)≠0:=neg_ne_zero.mpr (inv_ne_zero gn)
  have factor:∀ᶠ z in 𝓝[≠](a:ℂ),q z=p z/(z-(a:ℂ))^n:=by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds] with z h
    dsimp [q,p]
    rw [h,smul_eq_mul,mul_inv_rev,div_eq_mul_inv]
    ring
  have S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(q z).im≤0:=by
    filter_upwards [sign] with z h zi
    apply negative_inverse_preserves_imaginary_sign
    simpa only [F,Complex.sub_im,reality,sub_zero] using h zi
  have R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(q ((a:ℂ)+(t:ℂ))).im=0:=by
    filter_upwards [real] with t h
    simp only [q,F,Complex.neg_im,Complex.inv_im,Complex.sub_im,h,reality,sub_self,neg_zero,zero_div]
  obtain ⟨one,residue,_⟩:=visible_weyl_pole_simple_positive pos Q pn factor S R
  have eq1:F=ᶠ[𝓝 (a:ℂ)] fun z=>(z-(a:ℂ))*g z:=by
    filter_upwards [eq] with z h
    simpa only [one,pow_one,smul_eq_mul] using h
  have D:HasDerivAt (fun z=>(z-(a:ℂ))*g z) (g (a:ℂ)) (a:ℂ):=by
    simpa only [sub_self,zero_mul,one_mul,add_zero] using
      ((hasDerivAt_id' (a:ℂ)).sub_const (a:ℂ)).fun_mul G.differentiableAt.hasDerivAt
  have J:HasDerivAt F (g (a:ℂ)) (a:ℂ):=D.congr_of_eventuallyEq eq1
  have fder:HasDerivAt f (g (a:ℂ)) (a:ℂ):=by
    simpa only [F,sub_add_cancel] using J.add_const (f (a:ℂ))
  rw [fder.deriv]
  change 0<(-(g (a:ℂ))⁻¹).re at residue
  rw [Complex.neg_re,Complex.inv_re] at residue
  have ns:0<Complex.normSq (g (a:ℂ)):=Complex.normSq_pos.mpr gn
  exact neg_of_div_neg_left (neg_pos.mp residue) ns.le

#print axioms analytic_antiHerglotz_strict_derivative
end AdS4CFT3.Scalar.Thermal.Polar
