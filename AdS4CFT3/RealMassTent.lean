import AdS4CFT3.RealMassGram
import AdS4CFT3.QuantumTrial
/-! # Lower support functional for the real-mass Gram interaction
An elementary Lipschitz error only costs O(N); the leading L² constant is exact. -/
noncomputable section
namespace AdS4CFT3.MassGas.RealMass
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

def moment (a:ℝ) := ∫t:ℝ,|t| *feat a t
def extra (k a:ℝ) := 4*k*a^2
def probe (k A t:ℝ) := tent A (k*t)
lemma feat_cont (a:ℝ) : Continuous (feat a) := by unfold feat fr;fun_prop
lemma probe_cont (k A:ℝ) : Continuous (probe k A) := by unfold probe tent;fun_prop
lemma probe_nonneg (k A t:ℝ) : 0≤probe k A t := le_max_right _ _
lemma probe_bound {A:ℝ} (hA:0≤A) (k t:ℝ) : probe k A t≤A := max_le (by linarith only [abs_nonneg (k*t)]) hA
lemma tent_lip (A x y:ℝ) : tent A x≤tent A y+|x-y| := by
  unfold tent
  apply max_le
  · have hh:=abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at hh
    linarith only [hh,le_max_left (A-|y|) 0]
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
lemma probe_square {A k:ℝ} (hA:0<A) (hk:0<k) :
  Integrable (fun t=>probe k A t^2) ∧ (∫t,probe k A t^2)=2*A^3/(3*k) := by
  have H (t:ℝ) : probe k A t^2=A^4*(trial A (k*t))^2 := by unfold probe trial;field_simp <;> ring
  simp_rw [H]
  refine ⟨((integrable_comp_mul_left_iff (fun x=>trial A x^2) hk.ne').mpr (trial_square_integrable hA)).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x=>trial A x^2),abs_of_pos (inv_pos.mpr hk),smul_eq_mul,trial_square hA];field_simp <;> ring
lemma shift_int {f:ℝ→ℝ} (h:Integrable f) (c:ℝ) : Integrable (fun t=>f (t-c)) := by
  simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_right (volume:Measure ℝ) (-c)).integrable_comp_of_integrable h
lemma shift_integral (f:ℝ→ℝ) (c:ℝ) : (∫t,f (t-c))=∫t,f t := by simpa [sub_eq_add_neg] using integral_add_right_eq_self f (-c)
lemma feat_probe_int {a A:ℝ} (ha:0≤a) (hA:0≤A) (k c:ℝ) : Integrable (fun t=>feat a (t-c)*probe k A t) := by
  apply ((shift_int (feat_int ha) c).mul_const A).mono' (show Continuous (fun t:ℝ=>feat a (t-c)*probe k A t) from ((feat_cont a).comp (continuous_id.sub (continuous_const (y:=c)))).mul (probe_cont k A)).aestronglyMeasurable
  exact .of_forall fun t=>by rw [Real.norm_of_nonneg (mul_nonneg (feat_pos ha _) (probe_nonneg _ _ _))];exact mul_le_mul_of_nonneg_left (probe_bound hA k t) (feat_pos ha _)
lemma tent_reproduction {a k A:ℝ} (ha:0≤a) (hk:0<k) (hA:0≤A) (x:ℝ) :
    2*a*tent A x-k*moment a≤∫t,feat a (t-x/k)*probe k A t := by
  let c:=x/k
  have he (t:ℝ) : |x-k*t|=k*|t-c| := by
    have h:x-k*t= -(k*(t-c)) := by unfold c;field_simp <;> ring
    rw [h,abs_neg,abs_mul,abs_of_pos hk]
  have hh (t:ℝ) := tent_lip A x (k*t)
  simp_rw [he] at hh
  have hI:=shift_int (feat_int ha) c
  have hM:=shift_int (feat_moment ha) c
  have hb:=integral_mono ((hI.mul_const (tent A x)).sub (hM.const_mul k)) (feat_probe_int ha hA k c)
    (fun t=>by change feat a (t-c)*tent A x-k*(|t-c| *feat a (t-c))≤feat a (t-c)*probe k A t
               unfold probe
               nlinarith only [mul_le_mul_of_nonneg_left (hh t) (feat_pos ha (t-c))])
  change (∫t,feat a (t-c)*tent A x-k*(|t-c| *feat a (t-c)))≤_ at hb
  rw [integral_sub (hI.mul_const _) (hM.const_mul _),integral_mul_const,integral_const_mul,shift_integral,feat_mass ha] at hb
  have hW: (∫t,|t-c| *feat a (t-c))=moment a := shift_integral (fun t=>|t| *feat a t) c
  rwa [hW] at hb
end AdS4CFT3.MassGas.RealMass
