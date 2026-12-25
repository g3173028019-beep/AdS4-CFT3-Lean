import AdS4CFT3.HydroNonlinearRNRiemannPhaseDiagram
import Mathlib.Analysis.Calculus.LHopital

/-!
# Third-order contact of shock and rarefaction branches

The tangent sound speed does not determine the nonlinear Riemann
solver. We extract the first difference between the compressive and
expansive log-pressure laws. Their common linear coefficient is
a=√2/3; the analytic shock branch has cubic coefficient a/216, while
the rarefaction branch stays exactly linear.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def radical (x : ℝ) := 1+(2*waveSlope*Real.sinh (x/2))^2
def shockSlope (x : ℝ) := waveSlope*Real.cosh (x/2)/Real.sqrt (radical x)

theorem radical_pos (x : ℝ) : 0<radical x := by unfold radical; positivity
theorem shock_slope_pos (x : ℝ) : 0<shockSlope x :=
  div_pos (mul_pos waveSlope_pos (Real.cosh_pos _)) (Real.sqrt_pos.mpr (radical_pos x))

theorem slope_sq : waveSlope^2=2/9 := by unfold waveSlope; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num

theorem shock_slope (x : ℝ) : HasDerivAt compressCurve (shockSlope x) x := by
  have u:=(hasDerivAt_id' x).div_const 2
  have D:=(u.sinh.const_mul (2*waveSlope)).arsinh
  apply D.congr_deriv
  unfold shockSlope radical; ring

theorem slope_cont : Continuous shockSlope := by
  have C:Continuous (fun x:ℝ=>Real.cosh (x/2)) := Real.continuous_cosh.comp (continuous_id.div_const 2)
  have D:Continuous radical := by unfold radical; fun_prop
  exact (continuous_const.mul C).div (Real.continuous_sqrt.comp D) (fun x=>(Real.sqrt_pos.mpr (radical_pos x)).ne')

@[simp] theorem slope_seed : shockSlope 0=waveSlope := by simp [shockSlope,radical]
@[simp] theorem radical_seed : radical 0=1 := by simp [radical]

theorem shock_slope_excess (x : ℝ) :
    (shockSlope x-waveSlope)*(shockSlope x+waveSlope)*radical x=
    waveSlope^2*(1-4*waveSlope^2)*Real.sinh (x/2)^2 := by
  rw [show (shockSlope x-waveSlope)*(shockSlope x+waveSlope)=shockSlope x^2-waveSlope^2 by ring]
  unfold shockSlope
  rw [div_pow,mul_pow,Real.sq_sqrt (radical_pos x).le,Real.cosh_sq]
  field_simp [(radical_pos x).ne']; unfold radical; ring

theorem sinh_half_slope :
    Tendsto (fun x:ℝ=>Real.sinh (x/2)/x) (𝓝[≠] 0) (𝓝 (1/2:ℝ)) := by
  have h:HasDerivAt (fun t:ℝ=>Real.sinh (t/2)) (1/2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).div_const 2).sinh
  apply (hasDerivAt_iff_tendsto_slope.mp h).congr; intro x
  simp [slope_def_field]

/-- Rationalization avoids differentiating a singular quotient at its
removable origin. -/
theorem normalized_slope :
    Tendsto (fun x:ℝ=>(shockSlope x-waveSlope)/x^2) (𝓝[≠] 0) (𝓝 (waveSlope/72)) := by
  let a:=waveSlope
  have ap:0<a := waveSlope_pos
  have A:Tendsto radical (𝓝[≠] 0) (𝓝 1) := by
    have c:Continuous radical := by unfold radical; fun_prop
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have B:Tendsto shockSlope (𝓝[≠] 0) (𝓝 a) := by
    simpa only [slope_seed] using (slope_cont.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have t:=((sinh_half_slope.pow 2).const_mul (a^2*(1-4*a^2))).div (A.mul (B.add_const a)) (by positivity)
  have value:a^2*(1-4*a^2)*(1/2)^2/(1*(a+a))=a/72 := by
    have sq:a^2=2/9 := slope_sq
    rw [show 1-4*a^2=1/9 by rw [sq]; norm_num]
    field_simp [ap.ne']; ring
  rw [value] at t; apply t.congr'; filter_upwards [self_mem_nhdsWithin] with x hx
  have xn:x≠0 := hx
  have dn:0<shockSlope x+a := add_pos (shock_slope_pos x) ap
  have ident:=shock_slope_excess x
  change (shockSlope x-a)*(shockSlope x+a)*radical x=a^2*(1-4*a^2)*Real.sinh (x/2)^2 at ident
  change (a^2*(1-4*a^2)*(Real.sinh (x/2)/x)^2)/(radical x*(shockSlope x+a))=_
  field_simp [xn,(radical_pos x).ne',dn.ne']; linear_combination (norm:=ring) -ident

theorem compressive_cubic :
    Tendsto (fun x:ℝ=>(compressCurve x-waveSlope*x)/x^3) (𝓝[≠] 0) (𝓝 (waveSlope/216)) := by
  have D:∀x:ℝ,HasDerivAt (fun t=>compressCurve t-waveSlope*t) (shockSlope x-waveSlope) x := by
    intro x; simpa using (shock_slope x).fun_sub ((hasDerivAt_id' x).const_mul waveSlope)
  have Q:∀x:ℝ,HasDerivAt (fun t:ℝ=>t^3) (3*x^2) x := by intro x; simpa using (hasDerivAt_id' x).fun_pow 3
  apply HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall D) (Eventually.of_forall Q)
  · filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (show x≠0 from hx))
  · simpa using (D 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  · simpa using (Q 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  · have f:=normalized_slope.div_const 3
    rw [show waveSlope/72/3=waveSlope/216 by ring] at f
    apply f.congr; intro x; change (shockSlope x-waveSlope)/x^2/3=_; ring

theorem wave_cubic_sides :
    Tendsto (fun x:ℝ=>(waveCurve x-waveSlope*x)/x^3) (𝓝[>] 0) (𝓝 (waveSlope/216)) ∧
    Tendsto (fun x:ℝ=>(waveCurve x-waveSlope*x)/x^3) (𝓝[<] 0) (𝓝 0) := by
  constructor
  · have s:=compressive_cubic.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ)⊆{0}ᶜ from fun x h=>(ne_of_gt h)))
    apply s.congr'; filter_upwards [self_mem_nhdsWithin] with x hx; rw [compression_side (show 0≤x from le_of_lt hx)]
  · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'; filter_upwards [self_mem_nhdsWithin] with x hx
    simp [expansion_side (show x≤0 from le_of_lt hx)]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
