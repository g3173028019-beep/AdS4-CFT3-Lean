import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# The physical z-cutoff without an assumed unique radial crossing

For a general finite null cut z=R t/f(t,φ), the inverse radius need
not be monotone in t. Instead of treating the retained region as a
single radial interval, bracket its actual level set between two
intervals with endpoints p[b±C(pM)²], p=ε/R. For an O(t²) boundary
trace this squeezes the renormalized ray area within O(p), uniformly.
This statement even allows several crossings of the physical cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.RoughCutoff

def retained (p : ℝ) (f : ℝ→ℝ) := {t : ℝ | t∈Ioc (0:ℝ) 1 ∧ p*f t≤t}
def ray (p : ℝ) (f : ℝ→ℝ) := ∫t in retained p f,1/t^2
def band (C p M : ℝ) := C*(p*M)^2

theorem z_region {R ε t : ℝ} (R0 : 0<R) {f : ℝ→ℝ} (F : 0<f t) (T : t∈Ioc (0:ℝ) 1) :
    t∈retained (ε/R) f ↔ ε≤R*t/f t := by
  change (_ ∧ _)↔_
  rw [and_iff_right T,le_div_iff₀ F]
  rw [div_mul_eq_mul_div,div_le_iff₀ R0,mul_comm R t]

theorem borel (p : ℝ) {f : ℝ→ℝ} (F : Measurable f) : MeasurableSet (retained p f) :=
  measurableSet_Ioc.inter (measurableSet_le (measurable_const.mul F) measurable_id)

structure Trace (f : ℝ→ℝ) (b m M C : ℝ) : Prop where
  lower_pos : 0<m
  rim : b∈Icc m M
  curvature : 0≤C
  val : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M
  error : ∀t∈Ioc (0:ℝ) 1,|f t-b|≤C*t^2

theorem exact_sandwich {p b m M C : ℝ} (P : 0<p) {f : ℝ→ℝ} (H : Trace f b m M C)
    (small : band C p M<m) :
    Ioc (p*(b+band C p M)) 1⊆retained p f ∧ retained p f⊆Icc (p*(b-band C p M)) 1 := by
  let E:=band C p M
  have E0 : 0≤E := mul_nonneg H.curvature (sq_nonneg _)
  have bp:=H.lower_pos.trans_le H.rim.1
  have M0:=bp.trans_le H.rim.2
  have cap (t : ℝ) (T : t∈Ioc (0:ℝ) 1) (U : t≤p*M) : |f t-b|≤E := by
    exact (H.error t T).trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ T.1.le (mul_pos P M0).le).mpr U) H.curvature)
  constructor
  · intro t T
    have pos : 0<p*(b+E) := mul_pos P (add_pos_of_pos_of_nonneg bp E0)
    have I : t∈Ioc (0:ℝ) 1 := ⟨pos.trans T.1,T.2⟩
    refine ⟨I,?_⟩
    by_cases U : t≤p*M
    · exact (mul_le_mul_of_nonneg_left (by linarith only [(le_abs_self (f t-b)).trans (cap t I U)] : f t≤b+E) P.le).trans T.1.le
    · exact (mul_le_mul_of_nonneg_left (H.val t I).2 P.le).trans (le_of_not_ge U)
  · rintro t ⟨T,V⟩
    refine ⟨?_,T.2⟩
    by_cases U : t≤p*M
    · exact (mul_le_mul_of_nonneg_left (by linarith only [(neg_abs_le (f t-b)),cap t T U] : b-E≤f t) P.le).trans V
    · exact (mul_le_mul_of_nonneg_left (by linarith only [H.rim.2,E0] : b-E≤M) P.le).trans (le_of_not_ge U)

theorem truncated_density {a : ℝ} (A : 0<a) :
    IntegrableOn (fun t:ℝ=>1/t^2) (Icc a 1) := by
  have C : ContinuousOn (fun t:ℝ=>1/t^2) (Icc a 1) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn (fun x X=>pow_ne_zero 2 (A.trans_le X.1).ne')
  exact C.integrableOn_compact isCompact_Icc

theorem inverse_area {a : ℝ} (A : 0<a) (B : a≤1) : (∫t in Ioc a 1,1/t^2)=1/a-1 := by
  rw [←intervalIntegral.integral_of_le B]
  have D (x:ℝ) (X : x∈uIcc a 1) : HasDerivAt (fun y:ℝ=> -y⁻¹) (1/x^2) x := by
    rw [uIcc_of_le B] at X
    apply ((hasDerivAt_id' x).inv (A.trans_le X.1).ne').neg.congr_deriv; ring
  have I : IntervalIntegrable (fun t:ℝ=>1/t^2) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr ((truncated_density A).mono_set Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D I]; simp; ring

theorem ray_bracket {p b m M C : ℝ} (P : 0<p) {f : ℝ→ℝ} (H : Trace f b m M C)
    (small : band C p M<m) (below : p*(b+band C p M)≤1) :
    1/(p*(b+band C p M))-1≤ray p f ∧ ray p f≤1/(p*(b-band C p M))-1 := by
  let E:=band C p M
  have e0 : 0≤E := mul_nonneg H.curvature (sq_nonneg _)
  have bp:=H.lower_pos.trans_le H.rim.1
  have l : 0<p*(b-E) := mul_pos P (by linarith only [small,H.rim.1])
  have r : 0<p*(b+E) := mul_pos P (add_pos_of_pos_of_nonneg bp e0)
  have Z : p*(b-E)≤p*(b+E) := mul_le_mul_of_nonneg_left (by linarith only [e0]) P.le
  have T:=exact_sandwich P H small; have I:=(truncated_density l).mono_set T.2
  have pos : ∀t:ℝ,0≤1/t^2 := fun _=>one_div_nonneg.mpr (sq_nonneg _)
  constructor
  · rw [←inverse_area r below]
    exact setIntegral_mono_set I (ae_of_all _ pos) (Eventually.of_forall (fun _ h=>T.1 h))
  · rw [←inverse_area l (Z.trans below),←integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (truncated_density l) (ae_of_all _ pos) (Eventually.of_forall (fun _ h=>T.2 h))

theorem uniform_error {p b m M C : ℝ} (P : 0<p) {f : ℝ→ℝ} (H : Trace f b m M C)
    (small : band C p M≤m/2) (below : p*(b+band C p M)≤1) :
    |ray p f-1/(p*b)+1|≤(2*C*M^2/m^2)*p := by
  let E:=band C p M
  have e0 : 0≤E := mul_nonneg H.curvature (sq_nonneg _)
  have ml : 0<m := H.lower_pos
  have b0:=ml.trans_le H.rim.1
  have pos : 0<b-E := by linarith only [small,H.rim.1,ml]
  have plus : 0<b+E := add_pos_of_pos_of_nonneg b0 e0
  obtain ⟨L,U⟩:=ray_bracket P H (small.trans_lt (half_lt_self ml)) below
  have cmp (d:ℝ) (D : m/2≤d) : E/(p*b*d)≤(2*C*M^2/m^2)*p := by
    have d0:=(half_pos ml).trans_le D
    calc _≤E/(p*m*(m/2)) := by
           apply div_le_div_of_nonneg_left e0 (mul_pos (mul_pos P ml) (half_pos ml))
           exact mul_le_mul (mul_le_mul_of_nonneg_left H.rim.1 P.le) D (half_pos ml).le (mul_pos P b0).le
         _=_ := by unfold E band; field_simp [P.ne',ml.ne'] <;> ring
  have U0 : 1/(p*(b-E))-1/(p*b)=E/(p*b*(b-E)) := by field_simp [P.ne',b0.ne',pos.ne'] <;> ring
  have L0 : 1/(p*b)-1/(p*(b+E))=E/(p*b*(b+E)) := by field_simp [P.ne',b0.ne',plus.ne'] <;> ring
  apply abs_le.mpr; constructor
  · have W:=cmp (b+E) (by linarith only [H.rim.1,ml,e0]); rw [←L0] at W
    linarith only [L,W]
  · have W:=cmp (b-E) (by linarith only [H.rim.1,small]); rw [←U0] at W
    linarith only [U,W]

#print axioms z_region
#print axioms uniform_error
end AdS4CFT3.DiskQES.RoughCutoff
