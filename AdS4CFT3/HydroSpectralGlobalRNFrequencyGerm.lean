import AdS4CFT3.HydroSpectralGlobalRNFrequencyJets

/-!
# The resummed bulk and UV Taylor jets are the true global Green operators

For each closed half-plane center the two series converge in operator
norm on an ordinary complex disk of radius slope(a)/8. The series
agree there with the exact horizon Green maps at every physical point,
including an entire neighborhood on the real-frequency boundary.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN.Jets
open Hor.RN

def ratio (a : ℝ) (z : ℂ) := I*z/(ComplexMode.radius a:ℂ)

theorem ratio_lt {a : ℝ} (ha : a<3) {z : ℂ} (b : ‖z‖≤ComplexMode.radius a/2) :
    ‖ratio a z‖≤1/2 := by
  rw [ratio,norm_div,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (ComplexMode.rad_pos ha).le]
  apply (div_le_iff₀ (ComplexMode.rad_pos ha)).mpr; linarith only [b]

theorem point_sum {a : ℝ} (ha : a<3) (s z : ℂ) (D Y : X) (v r : ℝ) :
    HasSum (fun n : ℕ=>(ratio a z)^n*kernel a s D n Y v r) (Moments.total a (s+z) D Y v r) := by
  let L:ℂ:=ComplexMode.lag a v r
  let C:ℂ:=((2*ComplexMode.radius a*ComplexMode.lag a v r:ℝ):ℂ)*I
  have R : (ComplexMode.radius a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ComplexMode.rad_pos ha).ne'
  have id : ratio a z*C= -2*z*L := by
    unfold ratio C L; push_cast; rw [show I*z/(ComplexMode.radius a:ℂ)*(2*(ComplexMode.radius a:ℂ)*(ComplexMode.lag a v r:ℂ)*I)=
      I^2*(2*z*(ComplexMode.lag a v r:ℂ)) by field_simp [R] <;> ring]
    rw [I_sq]; ring
  let A:=Moments.wt a D v*Kernel.ex s (ComplexMode.lag a v r)
  have H:=((NormedSpace.expSeries_div_hasSum_exp (-2*z*L)).mul_left A).mul_right (DC.lift Y (ComplexMode.ray v r))
  rw [←Complex.exp_eq_exp_ℂ] at H
  have e : ∀n:ℕ,(ratio a z)^n*kernel a s D n Y v r=
      A*((-2*z*L)^n/(n.factorial:ℂ))*DC.lift Y (ComplexMode.ray v r) := by
    intro n; rw [←id,mul_pow]; unfold kernel ComplexMode.coeff A C; ring
  simp_rw [e]
  convert H using 1
  unfold Moments.total A Kernel.ex
  rw [show -2*(s+z)*((ComplexMode.lag a v r:ℝ):ℂ)= -2*s*(ComplexMode.lag a v r:ℂ)+ -2*z*L by unfold L; ring,
    Complex.exp_add]; ring

theorem inner_sum {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {z : ℂ}
    (b : ‖z‖≤ComplexMode.radius a/2) (D Y : X) (v : ℝ) :
    HasSum (fun n:ℕ=>(ratio a z)^n*inner a s D n Y v) (∫r in (0:ℝ)..1,Moments.total a (s+z) D Y v r) := by
  unfold inner
  apply ComplexMode.geometric_interchange (T:=fun n=>kernel a s D n Y v) (g:=fun r=>(Kernel.cost a D*‖Y‖)*ComplexMode.envelope r)
    zero_le_one (ratio_lt ha b) _ (ComplexMode.env_int.const_mul _) (fun n r h=>kernel_bound ha hs D n Y v h)
    (fun r _=>point_sum ha s z D Y v r)
  intro n
  have vmap : Measurable (fun r:ℝ=>(v,r)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (kernel_measurable ha s D n Y).comp vmap

theorem outer_sum {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {z : ℂ}
    (b : ‖z‖≤ComplexMode.radius a/2) (D Y : X) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    HasSum (fun n:ℕ=>(ratio a z)^n*outer a s D n Y u) (Kernel.V a (s+z) D Y u) := by
  apply ComplexMode.geometric_interchange hu.2 (ratio_lt ha b) (fun n=>inner_measurable ha s D n Y)
    (g:=fun _=>(2*Kernel.cost a D)*‖Y‖) intervalIntegrable_const (fun n v _=>inner_bound ha hs D n Y v)
  intro v h
  rw [←Moments.inn_true _ _ _ (show v∈Icc (0:ℝ) 1 from ⟨hu.1.trans h.1.le,h.2⟩)]
  exact inner_sum ha hs b D Y v

def radialGerm {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (z : ℂ) :=
  ComplexMode.series (ComplexMode.radius a) (radialCoeff ha hs D) (I*z)

def fluxGerm {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (z : ℂ) :=
  ComplexMode.series (ComplexMode.radius a) (traceCoeff ha hs) (I*z)

theorem germ_analytic {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) :
    AnalyticAt ℂ (radialGerm ha hs D) 0 ∧ AnalyticAt ℂ (fluxGerm ha hs) 0 := by
  have r:=ComplexMode.rad_pos ha
  have h:AnalyticAt ℂ (fun z:ℂ=>I*z) 0 := analyticAt_const.mul analyticAt_id
  have a1:=(ComplexMode.operator_holomorphic (E:=End) (M:=radialCoeff ha hs D) (G:=2*Kernel.cost a D) r (radial_norm ha hs D)).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  have a2:=(ComplexMode.operator_holomorphic (E:=(X→L[ℂ]ℂ)) (M:=traceCoeff ha hs) (G:=2*Kernel.cost a (1:X)) r (trace_norm ha hs)).analyticAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  change AnalyticAt ℂ (ComplexMode.series _ _ ∘ (fun z:ℂ=>I*z)) _ ∧
    AnalyticAt ℂ (ComplexMode.series _ _ ∘ (fun z:ℂ=>I*z)) _
  exact ⟨(by simpa only [mul_zero] using a1 : AnalyticAt ℂ _ (I*(0:ℂ))).comp h,
         (by simpa only [mul_zero] using a2 : AnalyticAt ℂ _ (I*(0:ℂ))).comp h⟩

theorem exact_radial {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {z : ℂ}
    (b : ‖z‖≤ComplexMode.radius a/2) (ht : 0≤(s+z).re) (D : X) :
    radialGerm ha hs D z=Kernel.op ha ht D := by
  ext Y u
  have w : ‖I*z‖≤ComplexMode.radius a/2 := by simpa only [norm_mul,norm_I,one_mul] using b
  have S:=ComplexMode.series_sum (E:=End) (M:=radialCoeff ha hs D) (G:=2*Kernel.cost a D) (ComplexMode.rad_pos ha) (radial_norm ha hs D) w
  have E:=(ContinuousMap.evalCLM ℂ u : X→L[ℂ]ℂ).hasSum ((ContinuousLinearMap.apply ℂ X Y).hasSum S)
  have em (n:ℕ) : radialCoeff ha hs D n Y u=outer a s D n Y u := rfl
  have R:HasSum (fun n:ℕ=>(ratio a z)^n*outer a s D n Y u) (radialGerm ha hs D z Y u) := by
    simpa only [ratio,radialGerm,map_smul,ContinuousLinearMap.apply_apply,ContinuousMap.evalCLM_apply,
      smul_eq_mul,em] using E
  exact R.unique (outer_sum ha hs b D Y u.property)

theorem exact_flux {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {z : ℂ}
    (b : ‖z‖≤ComplexMode.radius a/2) (ht : 0≤(s+z).re) :
    fluxGerm ha hs z=Kernel.J ha ht := by
  ext Y
  have w : ‖I*z‖≤ComplexMode.radius a/2 := by simpa only [norm_mul,norm_I,one_mul] using b
  have S:=ComplexMode.series_sum (E:=(X→L[ℂ]ℂ)) (M:=traceCoeff ha hs) (G:=2*Kernel.cost a (1:X)) (ComplexMode.rad_pos ha) (trace_norm ha hs) w
  have E:=(ContinuousLinearMap.apply ℂ ℂ Y).hasSum S
  have em (n:ℕ) : traceCoeff ha hs n Y=inner a s 1 n Y 0 := rfl
  have R:HasSum (fun n:ℕ=>(ratio a z)^n*inner a s 1 n Y 0) (fluxGerm ha hs z Y) := by
    simpa only [ratio,fluxGerm,map_smul,ContinuousLinearMap.apply_apply,smul_eq_mul,em] using E
  have H:=inner_sum ha hs b 1 Y 0
  rw [Moments.inn_true _ _ _ (by norm_num : (0:ℝ)∈Icc 0 1),Kernel.q_eq _ _ _ (by norm_num)] at H
  have one : DC.lift (1:X) 0=1 := rfl
  rw [one,Planar.f0] at H; simp only [one_mul,Complex.ofReal_one,div_one] at H
  exact R.unique H

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN.Jets
