import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A horizon Volterra kernel that also tolerates oscillatory infall

The optical phase need not converge as the nonextremal horizon is
approached along the real-frequency axis. Only its *modulus* must
grow outwards. The principal coefficient vanishes linearly at the
horizon. The vanishing radial integration length cancels its inverse.
This bound does not use analyticity of the hairy background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

/-- Interior coefficients on a finite exterior slab. There is no
assumption that the optical phase has any point value at the horizon. -/
structure Patch (R b c M : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) : Prop where
  width : R<b
  lower : 0<c
  cap : 0≤M
  phase : ContinuousOn w (Ioc R b)
  load : ContinuousOn V (Ioc R b)
  principal : ContinuousOn p (Ioc R b)
  nonzero : ∀ x∈Ioc R b,w x≠0
  order : MonotoneOn (fun x=>‖w x‖) (Ioc R b)
  bounded : ∀ x∈Ioc R b,‖V x‖≤M
  linear : ∀ x∈Ioc R b,c*(x-R)≤p x

variable {R b c M : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ}

abbrev Path (R b : ℝ) := C(Icc R b,ℂ)
def lift (hr : R≤b) (h : Path R b) (r : ℝ) := h (projIcc R b hr r)
lemma lift_cont (hr : R≤b) (h : Path R b) : Continuous (lift hr h) :=
  h.continuous.comp continuous_projIcc

def numerator (R : ℝ) (w f : ℝ→ℂ) (y : ℝ) := ∫x in R..y,w x*f x

/-- Integrals ignore the value at the singular endpoint. Masking only
outside the physical slab gives a globally measurable integrand. -/
def trim (R b : ℝ) (f : ℝ→ℂ) (x : ℝ) := if x∈Ioc R b then f x else 0
lemma trim_meas {f : ℝ→ℂ} (H : ContinuousOn f (Ioc R b)) : Measurable (trim R b f) :=
  H.measurable_piecewise continuousOn_const measurableSet_Ioc

lemma bounded_integrable {f : ℝ→ℂ} {B : ℝ} (m : Measurable f) (h : ∀ x,‖f x‖≤B) (a y : ℝ) :
    IntervalIntegrable f volume a y := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne m.aestronglyMeasurable (ae_of_all _ h)

def driving (R b : ℝ) (w V h : ℝ→ℂ) := trim R b (fun x=>w x*(V x*h x))
def inner (R b : ℝ) (w V h : ℝ→ℂ) (y : ℝ) := ∫x in R..y,driving R b w V h x
def flux (R b : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) (h : ℝ→ℂ) :=
  trim R b (fun y=>inner R b w V h y/(w y*(p y:ℂ)))
def integral (R b : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) (h : ℝ→ℂ) (r : ℝ) :=
  ∫y in R..r,flux R b w V p h y

lemma Patch.positive (A : Patch R b c M w V p) {x : ℝ} (e : x∈Ioc R b) : 0<p x :=
  (mul_pos A.lower (sub_pos.mpr e.1)).trans_le (A.linear x e)

lemma Patch.driving_meas (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b)) :
    Measurable (driving R b w V h) := trim_meas (A.phase.mul (A.load.mul H))

lemma Patch.driving_int (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b))
    {B : ℝ} (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) (x y : ℝ) :
    IntervalIntegrable (driving R b w V h) volume x y := by
  apply bounded_integrable (A.driving_meas H) (B:=‖w b‖*(M*B))
  intro u; unfold driving trim; split_ifs with e
  · simp only [norm_mul]; exact mul_le_mul (A.order e ⟨A.width,le_rfl⟩ e.2)
      (mul_le_mul (A.bounded u e) (bound u e) (norm_nonneg _) A.cap)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  · simpa only [norm_zero] using mul_nonneg (norm_nonneg (w b)) (mul_nonneg A.cap B0)

lemma Patch.inner_cont (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b))
    {B : ℝ} (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) : Continuous (inner R b w V h) :=
  intervalIntegral.continuous_primitive (A.driving_int H B0 bound) R

lemma Patch.flux_meas (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b))
    {B : ℝ} (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) : Measurable (flux R b w V p h) := by
  apply trim_meas
  exact (A.inner_cont H B0 bound).continuousOn.div (A.phase.mul (Complex.continuous_ofReal.comp_continuousOn A.principal))
    (fun x e=>mul_ne_zero (A.nonzero x e) (Complex.ofReal_ne_zero.mpr (A.positive e).ne'))

/-- Pointwise rather than global: the test-function cap need only
hold on the smaller radial interval to the left of the observation. -/
theorem Patch.flux_le_at (A : Patch R b c M w V p) {h : ℝ→ℂ} {y B : ℝ} (e : y∈Ioc R b)
    (bound : ∀ x∈Ioc R y,‖h x‖≤B) : ‖flux R b w V p h y‖≤M*B/c := by
  have B0:0≤B:=(norm_nonneg _).trans (bound y ⟨e.1,le_rfl⟩)
  have wp:0<‖w y‖:=norm_pos_iff.mpr (A.nonzero y e)
  have pp:=A.positive e
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=R) (b:=y) (f:=driving R b w V h)
    (C:=‖w y‖*(M*B)) (by
      intro x q; rw [uIoc_of_le e.1.le] at q
      have v:x∈Ioc R b:=⟨q.1,q.2.trans e.2⟩
      simp only [driving,trim,if_pos v,norm_mul]
      exact mul_le_mul (A.order v e q.2)
        (mul_le_mul (A.bounded x v) (bound x q) (norm_nonneg _) A.cap)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) wp.le)
  rw [abs_of_nonneg (sub_nonneg.mpr e.1.le)] at I
  rw [flux,trim,if_pos e,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp]
  apply (div_le_iff₀ (mul_pos wp pp)).mpr
  calc
    ‖inner R b w V h y‖ ≤ ‖w y‖*(M*B)*(y-R) := I
    _ = (M*B/c)*(‖w y‖*(c*(y-R))) := by field_simp [A.lower.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.linear y e) wp.le)
      (div_nonneg (mul_nonneg A.cap B0) A.lower.le)

lemma Patch.flux_bound (A : Patch R b c M w V p) {h : ℝ→ℂ} {B : ℝ}
    (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) (y : ℝ) : ‖flux R b w V p h y‖≤M*B/c := by
  by_cases e:y∈Ioc R b
  · exact A.flux_le_at e (fun x i=>bound x ⟨i.1,i.2.trans e.2⟩)
  · simpa only [flux,trim,if_neg e,norm_zero] using div_nonneg (mul_nonneg A.cap B0) A.lower.le

lemma Patch.flux_int (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b))
    {B : ℝ} (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) (x y : ℝ) :
    IntervalIntegrable (flux R b w V p h) volume x y :=
  bounded_integrable (A.flux_meas H B0 bound) (A.flux_bound B0 bound) x y

lemma Patch.integral_cont (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : ContinuousOn h (Ioc R b))
    {B : ℝ} (B0 : 0≤B) (bound : ∀ x∈Ioc R b,‖h x‖≤B) : Continuous (integral R b w V p h) :=
  intervalIntegral.continuous_primitive (A.flux_int H B0 bound) R

#print axioms Patch.flux_le_at
end AdS4CFT3.Scalar.Thermal.Jost
