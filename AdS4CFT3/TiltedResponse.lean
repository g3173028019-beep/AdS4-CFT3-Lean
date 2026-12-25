import AdS4CFT3.TiltedPressure
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Response of the tilted ABJM probability law
Convex secants prove convergence of finite-rank means.  The exact finite-rank
variance converges after integrating over any interval strictly inside the
physical strip; no convergence of the individual second derivatives is assumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Interval

def tiltedLaw (k n:ℕ) (w:ℝ) := (ensemble k n).tilted (fun x=>w*observable x)
def mean (k n:ℕ) (w:ℝ) := (∫x,observable x ∂tiltedLaw k n w)/size n
def response (k n:ℕ) (w:ℝ) := variance observable (tiltedLaw k n w)/size n
def meanLimit (k:ℕ) (w:ℝ) := rate k*w/sqrt (gap w)
lemma size_nonneg (n:ℕ) : 0≤size n := by unfold size;positivity

lemma pressure_analytic {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) :
    AnalyticAt ℝ (pressure k n) w := (analyticAt_cgf (strip_mem hk n hw)).div_const

lemma pressure_deriv {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) :
    deriv (pressure k n) w=mean k n w := by
  unfold pressure mean tiltedLaw; rw [deriv_div_const,integral_tilted_mul_self (strip_mem hk n hw)]

lemma pressure_deriv2 {k:ℕ} (hk:0<k) (n:ℕ) {w:ℝ} (hw:|w|<1) :
    deriv (deriv (pressure k n)) w=response k n w := by
  have hid (f:ℝ→ℝ) : deriv (deriv f) w=iteratedDeriv 2 f w := by
    rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one]
  rw [hid]; unfold pressure response tiltedLaw
  rw [iteratedDeriv_div_const,variance_tilted_mul (strip_mem hk n hw)]

lemma pressure_convex {k:ℕ} (hk:0<k) (n:ℕ) : ConvexOn ℝ (Ioo (-1:ℝ) 1) (pressure k n) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioo _ _)
  · exact fun x hx=>(pressure_analytic hk n (abs_lt.mpr hx)).continuousAt.continuousWithinAt
  · exact fun x hx=>(pressure_analytic hk n (abs_lt.mpr (interior_subset hx))).differentiableAt.differentiableWithinAt
  · exact fun x hx=>(pressure_analytic hk n (abs_lt.mpr (interior_subset hx))).deriv.differentiableAt.differentiableWithinAt
  · intro x hx;change 0≤deriv (deriv (pressure k n)) x
    rw [pressure_deriv2 hk n (abs_lt.mpr (interior_subset hx))]
    exact div_nonneg (variance_nonneg _ _) (size_nonneg n)

/-- A two-sided secant argument: differentiating the sequence is valid only
once, because all finite-rank pressures are convex. -/
theorem convex_deriv_limit {S:Set ℝ} (hS:IsOpen S) {w b:ℝ} (hw:w∈S)
    {f:ℕ→ℝ→ℝ} {F:ℝ→ℝ} (hc:∀n,ConvexOn ℝ S (f n)) (hd:∀n,DifferentiableAt ℝ (f n) w)
    (ht:∀y∈S,Tendsto (fun n=>f n y) atTop (𝓝 (F y))) (hF:HasDerivAt F b w) :
    Tendsto (fun n=>deriv (f n) w) atTop (𝓝 b) := by
  have hs {y} (hy:y∈S) :
      Tendsto (fun n=>slope (f n) w y) atTop (𝓝 (slope F w y)) := by
    simp only [slope_def_field];exact ((ht y hy).sub (ht w hw)).div_const _
  obtain ⟨hleft,hright⟩:=hasDerivAt_iff_tendsto_slope_left_right.mp hF
  apply tendsto_order.2;constructor
  · intro v hv
    have hw' : ∀ᶠ y:ℝ in 𝓝[<] w, y<w := self_mem_nhdsWithin
    have hS' : ∀ᶠ y:ℝ in 𝓝[<] w, y∈S := nhdsWithin_le_nhds (hS.mem_nhds hw)
    obtain ⟨y,hyw,hyS,hvy⟩ := (hw'.and (hS'.and (hleft.eventually (Ioi_mem_nhds hv)))).exists
    filter_upwards [(hs hyS).eventually (Ioi_mem_nhds hvy)] with n hn
    exact lt_of_lt_of_le hn ((slope_comm (f n) w y) ▸ (hc n).slope_le_deriv hyS hw hyw (hd n))
  · intro v hv
    have hw' : ∀ᶠ y:ℝ in 𝓝[>] w, w<y := self_mem_nhdsWithin
    have hS' : ∀ᶠ y:ℝ in 𝓝[>] w, y∈S := nhdsWithin_le_nhds (hS.mem_nhds hw)
    obtain ⟨y,hwy,hyS,hyv⟩ := (hw'.and (hS'.and (hright.eventually (Iio_mem_nhds hv)))).exists
    filter_upwards [(hs hyS).eventually (Iio_mem_nhds hyv)] with n hn
    exact lt_of_le_of_lt ((hc n).deriv_le_slope hw hyS hwy (hd n)) hn

lemma limit_deriv (k:ℕ) {w:ℝ} (hw:|w|<1) :
    HasDerivAt (limitCGF k) (meanLimit k w) w := by
  have hg:0<gap w := (slopes hw).2.2
  have h := ((((hasDerivAt_id' w).fun_pow 2).const_sub 1).sqrt hg.ne').const_sub 1
  apply (h.const_mul (rate k)).congr_deriv
  unfold meanLimit gap;dsimp;field_simp

/-- Pointwise convergence of the scaled mean of the genuine tilted ensemble. -/
theorem mean_limit {k:ℕ} (hk:0<k) {w:ℝ} (hw:|w|<1) :
    Tendsto (fun n=>mean k n w) atTop (𝓝 (meanLimit k w)) := by
  have H:=convex_deriv_limit (S:=Ioo (-1:ℝ) 1) isOpen_Ioo (abs_lt.mp hw)
    (pressure_convex hk) (fun n=>(pressure_analytic hk n hw).differentiableAt)
    (fun _ hy=>pressure_limit hk (abs_lt.mpr hy)) (limit_deriv k hw)
  exact H.congr (fun n=>pressure_deriv hk n hw)

lemma strip_interval {a b:ℝ} (ha:|a|<1) (hb:|b|<1) (hab:a≤b) {t:ℝ} (ht:t∈uIcc a b) : |t|<1 := by
  rw [uIcc_of_le hab] at ht;exact abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le ht.1,ht.2.trans_lt (abs_lt.mp hb).2⟩

theorem integrated_response {k:ℕ} (hk:0<k) (n:ℕ) {a b:ℝ} (ha:|a|<1) (hb:|b|<1) (hab:a≤b) :
    (∫ t in a..b,response k n t)=mean k n b-mean k n a := by
  have H : ∀t∈uIcc a b,HasDerivAt (deriv (pressure k n)) (response k n t) t := by
    intro t ht
    have hw:=strip_interval ha hb hab ht
    rw [←pressure_deriv2 hk n hw]
    exact (pressure_analytic hk n hw).deriv.differentiableAt.hasDerivAt
  have hd : ContinuousOn (deriv (deriv (pressure k n))) (uIcc a b) := fun t ht=>
    (pressure_analytic hk n (strip_interval ha hb hab ht)).deriv.deriv.continuousAt.continuousWithinAt
  have hc:ContinuousOn (response k n) (uIcc a b) := hd.congr (fun t ht=>(pressure_deriv2 hk n (strip_interval ha hb hab ht)).symm)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hc.intervalIntegrable,pressure_deriv hk n hb,pressure_deriv hk n ha]

/-- Weak, interval-level limit of the scaled variance; no pointwise second-derivative limit used. -/
theorem response_interval_limit {k:ℕ} (hk:0<k) {a b:ℝ} (ha:|a|<1) (hb:|b|<1) (hab:a≤b) :
    Tendsto (fun n=>∫t in a..b,response k n t) atTop (𝓝 (meanLimit k b-meanLimit k a)) :=
  ((mean_limit hk hb).sub (mean_limit hk ha)).congr (fun n=>(integrated_response hk n ha hb hab).symm)

def window (k n:ℕ) (d:ℝ) := (∫t in -d..d,response k n t)/(2*d)
theorem window_limit {k:ℕ} (hk:0<k) {d:ℝ} (hd:0<d) (hd':d<1) :
    Tendsto (fun n=>window k n d) atTop (𝓝 (rate k/sqrt (gap d))) := by
  have hd'':|d|<1 := by rwa [abs_of_pos hd]
  have H:=(response_interval_limit hk (a:= -d) (b:=d) (by simpa using hd'') hd'' (by linarith)).div_const (2*d)
  have hval:(meanLimit k d-meanLimit k (-d))/(2*d)=rate k/sqrt (gap d) := by
    unfold meanLimit;rw [gap_neg];field_simp;ring
  rw [←hval];exact H

/-- The second, shrinking-window limit is taken *after* the thermodynamic one. -/
theorem shrinking_window (k:ℕ) :
    Tendsto (fun d=>rate k/sqrt (gap d)) (𝓝[>] 0) (𝓝 (rate k)) := by
  have hc:ContinuousAt (fun d:ℝ=>rate k/sqrt (gap d)) 0 := by
    unfold gap;fun_prop (disch:=norm_num)
  simpa [gap] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

end AdS4CFT3.MassGas.Tilt
