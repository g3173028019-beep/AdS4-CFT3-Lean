import AdS4CFT3.HydroElectricRNFiniteKPolarFGChart
import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubic
/-!
# Physical normal coefficients in the actual FG radial chart

Transform a true Schwarzschild radial metric profile, including
its quadratic source correction, to the exact normalized FG
chart. The actual z³ normal coefficient acquires m/3 times the
source for spatial components and −2m/3 times the source for
the temporal prefactor. Since the mixed time metric field
carries an extra minus sign, its covariant FG variation is
−πtt+2m T/3. This checks the contact terms in the standard
holographic stress-tensor one-point dictionary as actual limits.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.FG

def fgCubic (a:ℝ) (G:ℝ→ℂ) (source c2 c3:ℂ):Prop:=
  Tendsto (fun x=>(G x-source-c2*(chart a x:ℂ)^2)/(chart a x:ℂ)^3)
    (𝓝[>](0:ℝ)) (𝓝 c3)

lemma complex_conformal_cubic (a:ℝ):
    Tendsto (fun x=>((conformal a x:ℂ)-1)/(x:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 ((1+(a:ℂ))/3)):=by
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (conformal_cubic a)
  have V:(((1+a)/3:ℝ):ℂ)=(1+(a:ℂ))/3:=by push_cast <;> ring
  rw [V] at h
  apply h.congr'
  filter_upwards [] with x
  change (((conformal a x-1)/x^3:ℝ):ℂ)=_
  push_cast <;> rfl

lemma complex_temporal_cubic (a:ℝ):
    Tendsto (fun x:ℝ=>((conformal a x:ℂ)*(lapse a x:ℂ)-1)/(x:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (-2*(1+(a:ℂ))/3)):=by
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (temporal_cubic a)
  have V:(((-2*(1+a)/3):ℝ):ℂ)= -2*(1+(a:ℂ))/3:=by push_cast <;> ring
  rw [V] at h
  apply h.congr'
  filter_upwards [] with x
  change (((conformal a x*lapse a x-1)/x^3:ℝ):ℂ)=_
  push_cast <;> rfl

lemma chart_ratio_complex (a:ℝ):
    Tendsto (fun x:ℝ=>(chart a x:ℂ)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (chart_normalized a)
  rw [ofReal_one] at h
  apply h.congr'
  filter_upwards [] with x
  change ((chart a x/x:ℝ):ℂ)=_
  push_cast <;> rfl

lemma chart_cube_inverse_ratio (a:ℝ):
    Tendsto (fun x:ℝ=>(x:ℂ)^3/(chart a x:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have h:=((chart_ratio_complex a).pow 3).inv₀ (by norm_num: (1:ℂ)^3≠0)
  simpa only [one_pow,inv_one,div_pow,inv_div] using h

lemma quadratic_chart_correction (a:ℝ):
    Tendsto (fun x:ℝ=>((x:ℂ)^2-(chart a x:ℂ)^2)/(x:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 0):=by
  have x:Tendsto (fun x:ℝ=>(x:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun x:ℝ=>(x:ℂ)^2):=Complex.continuous_ofReal.pow 2
    simpa using (((C.continuousAt (x:=(0:ℝ))).tendsto).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have h:=x.mul (complex_conformal_cubic a).neg
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [] with x
  have e:(chart a x:ℂ)^2=(x:ℂ)^2*(conformal a x:ℂ):=by
    unfold chart
    push_cast
    have P:(factor a x:ℂ)^2=(conformal a x:ℂ):=by exact_mod_cast conformal_sq a x
    rw [mul_pow,P]
  rw [e]
  ring

/-- Replacing x by the actual FG coordinate keeps the cubic
coefficient once the physical z² source term is subtracted.
The proof uses the normalized chart and its true cubic prefactor,
not just the weaker z/x→1 statement. -/
theorem raw_cubic_to_chart {a:ℝ} {G:ℝ→ℂ} {c2 c3:ℂ}
    (D:cubicTrace G c2 c3):fgCubic a G (G 0) c2 c3:=by
  unfold cubicTrace at D
  have H:=D.add ((quadratic_chart_correction a).const_mul c2)
  simp only [mul_zero,add_zero] at H
  have J:=(chart_cube_inverse_ratio a).mul H
  simp only [one_mul] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  have n:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.ne'
  have p:(chart a x:ℂ)≠0:=ofReal_ne_zero.mpr
    (mul_ne_zero X.ne' (Real.exp_pos _).ne')
  field_simp [n,p] <;> ring

/-- Multiplying by a unit UV prefactor with known cubic
normal coefficient shifts the metric normal data by that
coefficient times its leading source. -/
theorem multiplied_cubic {G F:ℝ→ℂ} {c2 c3 f3:ℂ}
    (G0:Tendsto G (𝓝[>](0:ℝ)) (𝓝 (G 0))) (F0:F 0=1)
    (D:cubicTrace G c2 c3)
    (F3:Tendsto (fun x=>(F x-1)/(x:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 f3)):
    cubicTrace (fun x=>F x*G x) c2 (c3+f3*G 0):=by
  unfold cubicTrace at *
  have h:=D.add (F3.mul G0)
  apply h.congr'
  filter_upwards [] with x
  rw [F0]
  ring

theorem spatial_normal_fg {a:ℝ} {G:ℝ→ℂ} {c2 c3:ℂ}
    (G0:Tendsto G (𝓝[>](0:ℝ)) (𝓝 (G 0))) (D:cubicTrace G c2 c3):
    fgCubic a (fun x=>(conformal a x:ℂ)*G x) (G 0) c2
      (c3+(1+(a:ℂ))/3*G 0):=by
  have h:=raw_cubic_to_chart (a:=a)
    (multiplied_cubic G0 (by simp [conformal0]) D (complex_conformal_cubic a))
  simpa only [conformal0,ofReal_one,one_mul] using h

theorem time_normal_fg {a:ℝ} {G:ℝ→ℂ} {c2 c3:ℂ}
    (G0:Tendsto G (𝓝[>](0:ℝ)) (𝓝 (G 0))) (D:cubicTrace G c2 c3):
    fgCubic a (fun x=> -(conformal a x:ℂ)*(lapse a x:ℂ)*G x) (-(G 0)) (-c2)
      (-c3+2*(1+(a:ℂ))/3*G 0):=by
  have h:=raw_cubic_to_chart (a:=a)
    (multiplied_cubic G0 (by norm_num [lapse]) D (complex_temporal_cubic a))
  unfold fgCubic at *
  have j: Tendsto (fun x:ℝ=> -(((conformal a x:ℂ)*(lapse a x:ℂ)*G x-
       (conformal a 0:ℂ)*(lapse a 0:ℂ)*G 0-c2*(chart a x:ℂ)^2)/(chart a x:ℂ)^3))
      (𝓝[>](0:ℝ)) (𝓝 (-c3+2*(1+(a:ℂ))/3*G 0)):=by
    convert h.neg using 1 <;> ring
  apply j.congr'
  filter_upwards [] with x
  simp only [conformal0,ofReal_one,one_mul]
  have e:lapse a 0=1:=by norm_num [lapse]
  rw [e]
  simp only [ofReal_one,one_mul]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.FG
