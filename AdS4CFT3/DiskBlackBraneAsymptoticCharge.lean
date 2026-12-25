import AdS4CFT3.DiskBlackBraneOnShellFirstLaw

/-!
# Asymptotic charge from finite thermal-disk area differences

It is in general invalid to differentiate an area asymptotic to obtain
a response asymptotic. Here the two strict supporting lines at the
ends of every logarithmic-radius chord bound the true UV charge.
Taking large or small radius first, and only then shrinking that
fixed chord, transfers the leading exponential asymptotic to the
charge. Both endpoint limits will be applied to the same exact disk.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def areaChord (w h x : ℝ) := ((logArea (x+h)-logArea x)/h)/exp (w*x)
def asympChord (c w h : ℝ) := (c*exp (w*h)-c)/h

theorem areaChord_limit {l : Filter ℝ} {c w : ℝ}
    (L : Tendsto (fun x=>logArea x/exp (w*x)) l (𝓝 c)) (h : ℝ)
    (shift : Tendsto (fun x:ℝ=>x+h) l l) :
    Tendsto (areaChord w h) l (𝓝 (asympChord c w h)) := by
  have A := (((L.comp shift).mul_const (exp (w*h))).sub L).div_const h
  apply A.congr'
  apply Eventually.of_forall
  intro x
  change (logArea (x+h)/exp (w*(x+h))*exp (w*h)-logArea x/exp (w*x))/h=_
  rw [mul_add,exp_add]
  unfold areaChord
  by_cases z : h=0
  · simp [z]
  · field_simp [z,(exp_pos _).ne']

theorem asympChord_right (c w : ℝ) : Tendsto (asympChord c w) (𝓝[>] 0) (𝓝 (c*w)) := by
  have D : HasDerivAt (fun h:ℝ=>c*exp (w*h)) (c*w) 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).const_mul w).exp.const_mul c).congr_deriv
    simp
  apply D.tendsto_slope_zero_right.congr'
  apply Eventually.of_forall; intro h
  simp only [zero_add,mul_zero,exp_zero,mul_one,smul_eq_mul,asympChord,div_eq_mul_inv]
  ring

theorem asympChord_left (c w : ℝ) : Tendsto (asympChord c w) (𝓝[<] 0) (𝓝 (c*w)) := by
  have D : HasDerivAt (fun h:ℝ=>c*exp (w*h)) (c*w) 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).const_mul w).exp.const_mul c).congr_deriv
    simp
  apply D.tendsto_slope_zero_left.congr'
  apply Eventually.of_forall; intro h
  simp only [zero_add,mul_zero,exp_zero,mul_one,smul_eq_mul,asympChord,div_eq_mul_inv]
  ring

theorem areaChord_upper {h : ℝ} (hp : 0<h) (w x : ℝ) :
    logResponse x/exp (w*x)<areaChord w h x := by
  have H := (logArea_secant (show x<x+h by linarith)).1
  rw [show x+h-x=h by ring] at H
  exact div_lt_div_of_pos_right H (exp_pos _)

theorem areaChord_lower {h : ℝ} (hn : h<0) (w x : ℝ) :
    areaChord w h x<logResponse x/exp (w*x) := by
  have H := (logArea_secant (show x+h<x by linarith)).2
  rw [show x-(x+h)= -h by ring,←neg_sub (logArea (x+h)) (logArea x),neg_div_neg_eq] at H
  exact div_lt_div_of_pos_right H (exp_pos _)

theorem canonical_response_asymptotic {l : Filter ℝ} {w c : ℝ}
    (shift : ∀ h:ℝ, Tendsto (fun x=>x+h) l l)
    (L : Tendsto (fun x=>logArea x/exp (w*x)) l (𝓝 c)) :
    Tendsto (fun x=>logResponse x/exp (w*x)) l (𝓝 (c*w)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have sign : ∀ᶠ h:ℝ in 𝓝[<] 0, h<0 := self_mem_nhdsWithin
    obtain ⟨h,hh,I⟩ := (sign.and ((asympChord_left c w).eventually_const_lt ha)).exists
    filter_upwards [(areaChord_limit L h (shift h)).eventually_const_lt I] with x hx
    exact hx.trans (areaChord_lower hh w x)
  · intro b hb
    have sign : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
    obtain ⟨h,hh,I⟩ := (sign.and ((asympChord_right c w).eventually_lt_const hb)).exists
    filter_upwards [(areaChord_limit L h (shift h)).eventually_lt_const I] with x hx
    exact (areaChord_upper hh w x).trans hx

#print axioms canonical_response_asymptotic
end AdS4CFT3.DiskThermal.BlackBrane
