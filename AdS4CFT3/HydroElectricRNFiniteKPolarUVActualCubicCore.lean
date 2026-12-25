import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-!
# Cubic UV coefficients from actual regular slope quotients

If a radial metric component has true interior slope x R(x),
where R has a value and a right derivative at x=0, then the
actual boundary cubic normal coefficient is R'(0)/3, after
subtracting the quadratic boundary source correction R(0)/2.
This is a statement about true one-sided limits, not formal jets.
No third derivative or assumed analytic expansion is required.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma real_cubic_from_rate {G R:ℝ→ℝ} {c2 c3:ℝ}
    (C:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (x*R x) x)
    (V:R 0=2*c2) (J:HasDerivWithinAt R (3*c3) (Ici 0) 0):
    Tendsto (fun x=>(G x-G 0-c2*x^2)/x^3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
  have L:=hasDerivWithinAt_iff_tendsto_slope.mp J
  rw [Ici_sdiff_left] at L
  have E:Tendsto (fun x:ℝ=>(R x-2*c2)/x) (𝓝[>](0:ℝ)) (𝓝 (3*c3)):=by
    apply L.congr'
    filter_upwards [] with x
    rw [slope_def_field,sub_zero,V]
  have E₁:Tendsto (fun x:ℝ=>(x*R x-2*c2*x)/(3*x^2)) (𝓝[>](0:ℝ)) (𝓝 c3):=by
    have Q:Tendsto (fun x:ℝ=>((R x-2*c2)/x)/3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
      convert E.div_const 3 using 1 <;> ring
    apply Q.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    field_simp [X.ne'] <;> ring
  apply HasDerivAt.lhopital_zero_right_on_Ico (b:=1) zero_lt_one
    (f':=fun x:ℝ=>x*R x-2*c2*x) (g':=fun x:ℝ=>3*x^2)
  · intro x X
    exact (((D x X).sub (hasDerivAt_const x (G 0))).sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul c2)).congr_deriv (by simp <;> ring)
  · intro x X
    simpa using (hasDerivAt_id' x).fun_pow 3
  · exact (C.sub continuousOn_const).sub ((continuous_id.pow 2).continuousOn.const_mul c2)
  · exact (continuous_id.pow 3).continuousOn
  · intro x X
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 X.1.ne')
  · simp
  · simp
  · exact E₁

lemma projected_rate_re {G R:ℝ→ℂ} {c2 c3:ℂ}
    (C:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt G ((x:ℂ)*R x) x)
    (V:R 0=2*c2) (J:HasDerivWithinAt R (3*c3) (Ici 0) 0):
    Tendsto (fun x:ℝ=>((G x).re-(G 0).re-c2.re*x^2)/x^3) (𝓝[>](0:ℝ)) (𝓝 c3.re):=by
  apply real_cubic_from_rate (R:=fun x=>(R x).re)
    (Complex.continuous_re.comp_continuousOn C)
  · intro x X
    have h:HasDerivAt (fun x=>(G x).re) (((x:ℂ)*R x).re) x:=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (D x X)
    apply h.congr_deriv
    simp [Complex.mul_re]
  · rw [V]
    simp [Complex.mul_re]
  · have h:HasDerivWithinAt (fun x=>(R x).re) ((3*c3).re) (Ici 0) 0:=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 J
    apply h.congr_deriv
    simp [Complex.mul_re]

lemma projected_rate_im {G R:ℝ→ℂ} {c2 c3:ℂ}
    (C:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt G ((x:ℂ)*R x) x)
    (V:R 0=2*c2) (J:HasDerivWithinAt R (3*c3) (Ici 0) 0):
    Tendsto (fun x:ℝ=>((G x).im-(G 0).im-c2.im*x^2)/x^3) (𝓝[>](0:ℝ)) (𝓝 c3.im):=by
  apply real_cubic_from_rate (R:=fun x=>(R x).im)
    (Complex.continuous_im.comp_continuousOn C)
  · intro x X
    have h:HasDerivAt (fun x=>(G x).im) (((x:ℂ)*R x).im) x:=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D x X)
    apply h.congr_deriv
    simp [Complex.mul_im]
  · rw [V]
    simp [Complex.mul_im]
  · have h:HasDerivWithinAt (fun x=>(R x).im) ((3*c3).im) (Ici 0) 0:=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 J
    apply h.congr_deriv
    simp [Complex.mul_im]

/-- Coordinate projection applies the real L'Hôpital theorem
to a genuinely complex-valued metric perturbation. -/
theorem complex_cubic_from_rate {G R:ℝ→ℂ} {c2 c3:ℂ}
    (C:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt G ((x:ℂ)*R x) x)
    (V:R 0=2*c2) (J:HasDerivWithinAt R (3*c3) (Ici 0) 0):
    Tendsto (fun x:ℝ=>(G x-G 0-c2*(x:ℂ)^2)/(x:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
  have Rl:=projected_rate_re C D V J
  have Il:=projected_rate_im C D V J
  have r:=Complex.continuous_ofReal.continuousAt.tendsto.comp Rl
  have i:=Complex.continuous_ofReal.continuousAt.tendsto.comp Il
  have L:=r.add (i.mul_const I)
  rw [Complex.re_add_im] at L
  apply L.congr'
  filter_upwards [] with x
  let z:ℂ:=(G x-G 0-c2*(x:ℂ)^2)/(x:ℂ)^3
  have e:z=↑z.re+↑z.im*I:=(Complex.re_add_im z).symm
  change _=z
  rw [e]
  simp only [Function.comp_apply,z,←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero] <;> push_cast <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
