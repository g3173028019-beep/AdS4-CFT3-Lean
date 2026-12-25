import AdS4CFT3.HydroSpectralGlobalRNWave
import AdS4CFT3.HorizonRNFrequencyGreen

/-!
# Operator-norm Taylor coefficients at arbitrary retarded frequencies

The ordinary nonnegative horizon lag grows logarithmically. Factoring
the center phase from the Taylor coefficients preserves the integrable
r⁻¹ᐟ² envelope uniformly in its center, even directly on the imaginary
axis. This furnishes radial and boundary-flux Taylor series in actual
complex neighborhoods, rather than assuming analyticity from causality.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN.Jets
open Hor.RN

def kernel (a : ℝ) (s : ℂ) (D : X) (n : ℕ) (Y : X) (v r : ℝ) :=
  (Moments.wt a D v*Kernel.ex s (ComplexMode.lag a v r))*
    ComplexMode.coeff a n v r*DC.lift Y (ComplexMode.ray v r)

def inner (a : ℝ) (s : ℂ) (D : X) (n : ℕ) (Y : X) (v : ℝ) :=
  ∫ r in (0:ℝ)..1,kernel a s D n Y v r

def outer (a : ℝ) (s : ℂ) (D : X) (n : ℕ) (Y : X) (u : ℝ) :=
  ∫ v in u..1,inner a s D n Y v

theorem kernel_measurable {a : ℝ} (ha : a<3) (s : ℂ) (D : X) (n : ℕ) (Y : X) :
    Measurable (fun z : ℝ × ℝ => kernel a s D n Y z.1 z.2) := by
  have cp : Continuous (Kernel.ex s) := by unfold Kernel.ex; fun_prop
  have ray : Continuous (fun z : ℝ × ℝ => ComplexMode.ray z.1 z.2) := by unfold ComplexMode.ray; fun_prop
  exact ((((Moments.wtM a D).comp measurable_fst).mul (cp.measurable.comp (ComplexMode.lag_m ha))).mul
    (ComplexMode.coeff_m ha n)).mul ((DC.liftC Y).measurable.comp ray.measurable)

theorem kernel_bound {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y : X)
    (v : ℝ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    ‖kernel a s D n Y v r‖≤(Kernel.cost a D*‖Y‖)*ComplexMode.envelope r := by
  have g:=Kernel.cost_non ha D
  have wd : ‖Moments.wt a D v*Kernel.ex s (ComplexMode.lag a v r)‖≤Kernel.cost a D := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (Kernel.ex_le hs
      (ComplexMode.lag_estimate ha hr v).1)).trans (Moments.wtB ha D v)
  unfold kernel; rw [norm_mul,norm_mul]
  have e:=ComplexMode.coefficient_bound ha hr n v
  exact (mul_le_mul (mul_le_mul wd e (norm_nonneg _) g) (DC.lift_bound Y _)
    (norm_nonneg _) (mul_nonneg g ((norm_nonneg _).trans e))).trans_eq (by ring)

theorem kernel_int {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y : X) (v : ℝ) :
    IntervalIntegrable (kernel a s D n Y v) volume 0 1 := by
  apply (ComplexMode.env_int.const_mul (Kernel.cost a D*‖Y‖)).mono_fun'
    ((kernel_measurable ha s D n Y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr=>kernel_bound ha hs D n Y v hr)

theorem inner_bound {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y : X) (v : ℝ) :
    ‖inner a s D n Y v‖≤(2*Kernel.cost a D)*‖Y‖ := by
  have b:=intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ (fun r hr=>kernel_bound ha hs D n Y v hr)) (ComplexMode.env_int.const_mul (Kernel.cost a D*‖Y‖))
  rw [intervalIntegral.integral_const_mul,ComplexMode.env_total] at b
  exact b.trans_eq (by ring)

theorem inner_measurable {a : ℝ} (ha : a<3) (s : ℂ) (D : X) (n : ℕ) (Y : X) :
    Measurable (inner a s D n Y) := by
  unfold inner; simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (kernel_measurable ha s D n Y).stronglyMeasurable.integral_prod_right'.measurable

theorem inner_int {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y : X) (x y : ℝ) :
    IntervalIntegrable (inner a s D n Y) volume x y :=
  DC.bounded_int (inner_measurable ha s D n Y) (inner_bound ha hs D n Y) x y

theorem outer_bound {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y : X)
    {u : ℝ} (h : u∈Icc (0:ℝ) 1) : ‖outer a s D n Y u‖≤(2*Kernel.cost a D)*‖Y‖ := by
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=1) (f:=inner a s D n Y)
    (fun v _=>inner_bound ha hs D n Y v)
  rw [abs_of_nonneg (sub_nonneg.mpr h.2)] at b
  exact b.trans (mul_le_of_le_one_right (by have:=Kernel.cost_non ha D; positivity) (by linarith only [h.1]))

theorem inner_add {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) (Y Z : X) (u : ℝ) :
    inner a s D n (Y+Z) u=inner a s D n Y u+inner a s D n Z u := by
  unfold inner; rw [←intervalIntegral.integral_add (kernel_int ha hs D n Y u) (kernel_int ha hs D n Z u)]
  apply intervalIntegral.integral_congr; intro r _; unfold kernel DC.lift; simp [mul_add]

theorem inner_smul (a : ℝ) (s : ℂ) (D : X) (n : ℕ) (c : ℂ) (Y : X) (u : ℝ) :
    inner a s D n (c • Y) u=c*inner a s D n Y u := by
  unfold inner; rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro r _; unfold kernel DC.lift
  change _*(c*_)=c*(_*_); ring

def bdyLin {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (n : ℕ) : X→ₗ[ℂ]ℂ where
  toFun Y := inner a s 1 n Y 0
  map_add' Y Z := inner_add ha hs 1 n Y Z 0
  map_smul' c Y := inner_smul a s 1 n c Y 0

def radLin {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) : X→ₗ[ℂ]X where
  toFun Y := ⟨fun u=>outer a s D n Y u,(DC.tailC (inner_int ha hs D n Y) 1).comp continuous_subtype_val⟩
  map_add' Y Z := by
    ext u; change outer a s D n (Y+Z) u=outer a s D n Y u+outer a s D n Z u
    unfold outer; simp_rw [inner_add ha hs]
    exact intervalIntegral.integral_add (inner_int ha hs D n Y ..) (inner_int ha hs D n Z ..)
  map_smul' c Y := by
    ext u; change outer a s D n (c • Y) u=c*outer a s D n Y u
    unfold outer; simp_rw [inner_smul]; exact intervalIntegral.integral_const_mul ..

def radialCoeff {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) : End :=
  (radLin ha hs D n).mkContinuous (2*Kernel.cost a D) (fun Y=>
    (ContinuousMap.norm_le _ (by have:=Kernel.cost_non ha D; positivity)).mpr (fun u=>outer_bound ha hs D n Y u.property))

def traceCoeff {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (n : ℕ) : X→L[ℂ]ℂ :=
  (bdyLin ha hs n).mkContinuous (2*Kernel.cost a 1) (fun Y=>inner_bound ha hs 1 n Y 0)

theorem radial_norm {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D : X) (n : ℕ) :
    ‖radialCoeff ha hs D n‖≤2*Kernel.cost a D :=
  (radLin ha hs D n).mkContinuous_norm_le (by have:=Kernel.cost_non ha D; positivity) _

theorem trace_norm {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (n : ℕ) :
    ‖traceCoeff ha hs n‖≤2*Kernel.cost a 1 :=
  (bdyLin ha hs n).mkContinuous_norm_le (by have:=Kernel.cost_non ha (1:X); positivity) _

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN.Jets
