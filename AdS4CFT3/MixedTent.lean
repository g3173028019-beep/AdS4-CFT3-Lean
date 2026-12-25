import AdS4CFT3.RealMassTent
import AdS4CFT3.TiltedTrialDensity
/-! # Gram support with asymmetric confinement and real momentum mass
The tested tent is not symmetric. A fixed Lipschitz loss costs only O(N). -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas RealMass Tilt Real MeasureTheory Filter Set
open scoped Topology
def probeW (w k A t:ℝ):=tentW w A (k*t)
lemma probe_cont (w k A:ℝ) : Continuous (probeW w k A):=
  (continuous_const.sub ((trap_cont w).comp (continuous_const.mul continuous_id))).max continuous_const
lemma nneg (w k A t:ℝ) : 0≤probeW w k A t:=le_max_right _ _
lemma bounded {w A:ℝ} (hw:|w|<1) (hA:0≤A) (k t:ℝ) : probeW w k A t≤A:=
  max_le (by linarith only [trap_nonneg hw.le (k*t)]) hA
lemma lip {w:ℝ} (hw:|w|<1) (A x y:ℝ) : tentW w A x≤tentW w A y+2*|x-y| := by
  have hh:=abs_sub_abs_le_abs_sub y x;rw [abs_sub_comm y x] at hh
  have h':w*(x-y)≤|x-y| := by
    calc _≤|w*(x-y)|:=le_abs_self _
         _=|w| *|x-y|:=abs_mul _ _
         _≤1*|x-y|:=mul_le_mul_of_nonneg_right hw.le (abs_nonneg _)
         _=_:=one_mul _
  unfold tentW trap
  apply max_le
  · linarith only [hh,h',le_max_left (A-(|y|-w*y)) 0]
  · positivity
lemma probe_square {w A k:ℝ} (hw:|w|<1) (hA:0<A) (hk:0<k) :
    Integrable (fun t=>probeW w k A t^2) ∧ (∫t,probeW w k A t^2)=2*A^3/(3*k*gap w) := by
  have hg:0<gap w:=(slopes hw).2.2
  have he(t:ℝ):probeW w k A t^2=(A^4/gap w^2)*(density w A (k*t))^2:=by
    unfold probeW density trial tentW tent;rw [abs_of_nonneg (trap_nonneg hw.le _)];field_simp <;> ring
  have H:=rho_square hw hA
  simp_rw [he]
  refine ⟨((integrable_comp_mul_left_iff (fun x=>density w A x^2) hk.ne').mpr H.1).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x=>density w A x^2),abs_of_pos (inv_pos.mpr hk),smul_eq_mul,H.2];field_simp <;> ring
lemma feat_probe_int {a A w:ℝ} (ha:0≤a) (hA:0≤A) (hw:|w|<1) (k c:ℝ) :
    Integrable (fun t=>feat a (t-c)*probeW w k A t) := by
  have hc:Continuous (fun t:ℝ=>feat a (t-c)*probeW w k A t):=((feat_cont a).comp (continuous_id.sub (continuous_const (y:=c)))).mul (probe_cont w k A)
  apply ((shift_int (feat_int ha) c).mul_const A).mono' hc.aestronglyMeasurable
  exact .of_forall fun t=>by rw [Real.norm_of_nonneg (mul_nonneg (feat_pos ha _) (nneg _ _ _ _))];exact mul_le_mul_of_nonneg_left (bounded hw hA k t) (feat_pos ha _)
lemma reproduction {w a k A:ℝ} (hw:|w|<1) (ha:0≤a) (hk:0<k) (hA:0≤A) (x:ℝ) :
    2*a*tentW w A x-2*k*RealMass.moment a≤∫t,feat a (t-x/k)*probeW w k A t := by
  let c:=x/k
  have he (t:ℝ) : |x-k*t|=k*|t-c| := by
    have h:x-k*t= -(k*(t-c)) := by unfold c;field_simp <;> ring
    rw [h,abs_neg,abs_mul,abs_of_pos hk]
  have hh (t:ℝ) := lip hw A x (k*t)
  simp_rw [he] at hh
  have hI:=shift_int (feat_int ha) c
  have hM:=shift_int (feat_moment ha) c
  have hb:=integral_mono ((hI.mul_const (tentW w A x)).sub (hM.const_mul (2*k))) (feat_probe_int ha hA hw k c)
    (fun t=>by change feat a (t-c)*tentW w A x-2*k*(|t-c| *feat a (t-c))≤feat a (t-c)*probeW w k A t
               unfold probeW
               nlinarith only [mul_le_mul_of_nonneg_left (hh t) (feat_pos ha (t-c))])
  change (∫t,feat a (t-c)*tentW w A x-2*k*(|t-c| *feat a (t-c)))≤_ at hb
  rw [integral_sub (hI.mul_const _) (hM.const_mul _),integral_mul_const,integral_const_mul,shift_integral,feat_mass ha] at hb
  have hW:(∫t,|t-c| *feat a (t-c))=RealMass.moment a:=shift_integral (fun t=>|t| *feat a t) c
  rwa [hW] at hb
end AdS4CFT3.MassGas.Mixed
