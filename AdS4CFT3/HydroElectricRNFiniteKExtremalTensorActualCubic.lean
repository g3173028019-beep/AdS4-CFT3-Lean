import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorUV
import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubicCore
/-!
# Real one-sided cubic stress coefficient from the actual tensor jets

The verified extremal tensor UV dictionary supplies true
first and second metric derivative profiles and the
boundary third derivative. Apply the one-sided L'Hôpital
argument to their real and imaginary parts to recover
the actual cubic Taylor limit after the quadratic Ward
contact subtraction. No formal radial series is assumed.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma real_cubic_from_actual_chain {G D DD:ℝ→ℝ} {c2 c3:ℝ}
    (GC:ContinuousOn G (Ico 0 1)) (DC:ContinuousOn D (Ico 0 1))
    (P:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (D x) x)
    (Q:∀x∈Ioo (0:ℝ) 1,HasDerivAt D (DD x) x)
    (E:D 0=0) (F:DD 0=2*c2) (J:HasDerivWithinAt DD (6*c3) (Ici 0) 0):
    Tendsto (fun x=>(G x-G 0-c2*x^2)/x^3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
  have L:=hasDerivWithinAt_iff_tendsto_slope.mp J
  rw [Ici_sdiff_left] at L
  have W:Tendsto (fun x:ℝ=>(DD x-2*c2)/x) (𝓝[>](0:ℝ)) (𝓝 (6*c3)):=by
    apply L.congr'
    filter_upwards [] with x
    rw [slope_def_field,sub_zero,F]
  have W':Tendsto (fun x:ℝ=>(DD x-2*c2)/(2*x)) (𝓝[>](0:ℝ)) (𝓝 (3*c3)):=by
    have T: Tendsto (fun x:ℝ=>((DD x-2*c2)/x)/2) (𝓝[>](0:ℝ)) (𝓝 (3*c3)):=by
      convert W.div_const 2 using 1 <;>ring
    apply T.congr'
    filter_upwards [] with x
    ring
  have L2:Tendsto (fun x=>(D x-2*c2*x)/x^2) (𝓝[>](0:ℝ)) (𝓝 (3*c3)):=by
    apply HasDerivAt.lhopital_zero_right_on_Ico (b:=1) zero_lt_one
      (f':=fun x:ℝ=>DD x-2*c2) (g':=fun x:ℝ=>2*x)
    · intro x X
      exact ((Q x X).sub ((hasDerivAt_id' x).const_mul (2*c2))).congr_deriv (by ring)
    · intro x X
      simpa [pow_two] using (hasDerivAt_id' x).fun_pow 2
    · exact DC.sub ((continuous_id.const_mul (2*c2)).continuousOn)
    · exact (continuous_id.pow 2).continuousOn
    · intro x X;exact mul_ne_zero (by norm_num) X.1.ne'
    · simp [E]
    · simp
    · exact W'
  have L3:Tendsto (fun x=>(D x-2*c2*x)/(3*x^2)) (𝓝[>](0:ℝ)) (𝓝 c3):=by
    have T:Tendsto (fun x=>((D x-2*c2*x)/x^2)/3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
      convert L2.div_const 3 using 1 <;>ring
    apply T.congr'
    filter_upwards [] with x
    ring
  apply HasDerivAt.lhopital_zero_right_on_Ico (b:=1) zero_lt_one
    (f':=fun x:ℝ=>D x-2*c2*x) (g':=fun x:ℝ=>3*x^2)
  · intro x X
    exact (((P x X).sub (hasDerivAt_const x (G 0))).sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul c2)).congr_deriv (by simp <;>ring)
  · intro x X;simpa using (hasDerivAt_id' x).fun_pow 3
  · exact (GC.sub continuousOn_const).sub ((continuous_id.pow 2).continuousOn.const_mul c2)
  · exact (continuous_id.pow 3).continuousOn
  · intro x X;exact mul_ne_zero (by norm_num) (pow_ne_zero 2 X.1.ne')
  · simp
  · simp
  · exact L3

theorem complex_actual_cubic_from_chain {G D DD:ℝ→ℂ} {c2 c3:ℂ}
    (GC:ContinuousOn G (Ico 0 1)) (DC:ContinuousOn D (Ico 0 1))
    (P:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (D x) x)
    (Q:∀x∈Ioo (0:ℝ) 1,HasDerivAt D (DD x) x)
    (E:D 0=0) (F:DD 0=2*c2) (J:HasDerivWithinAt DD (6*c3) (Ici 0) 0):
    Tendsto (fun x:ℝ=>(G x-G 0-c2*(x:ℂ)^2)/(x:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 c3):=by
  have Rl:=real_cubic_from_actual_chain (G:=fun x=>(G x).re) (D:=fun x=>(D x).re) (DD:=fun x=>(DD x).re)
    (c2:=c2.re) (c3:=c3.re) (Complex.continuous_re.comp_continuousOn GC) (Complex.continuous_re.comp_continuousOn DC)
    (fun x X=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (P x X))
    (fun x X=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Q x X)) (by rw [E];simp)
    (by rw [F];simp [Complex.mul_re])
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 J).congr_deriv (by simp [Complex.mul_re]))
  have Il:=real_cubic_from_actual_chain (G:=fun x=>(G x).im) (D:=fun x=>(D x).im) (DD:=fun x=>(DD x).im)
    (c2:=c2.im) (c3:=c3.im) (Complex.continuous_im.comp_continuousOn GC) (Complex.continuous_im.comp_continuousOn DC)
    (fun x X=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (P x X))
    (fun x X=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (Q x X)) (by rw [E];simp)
    (by rw [F];simp [Complex.mul_im])
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 J).congr_deriv (by simp [Complex.mul_im]))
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
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero] <;>push_cast<;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
