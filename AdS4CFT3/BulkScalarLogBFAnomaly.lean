import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The logarithmic BF pair and the disk Hardy energy anomaly

This file treats the two actual radial indicial solutions at the
AdS₄ mass m²L²=−9/4. For a fixed transverse ray of the vacuum disk
the leading coefficients are constant in depth. The gauge invariant
field is z^(3/2)(A log(z/ell)+B). We integrate the completed energy
exactly, rather than applying the normalizable no-log boundary theorem
outside its hypotheses. The finite part remembers the arbitrary
renormalization scale when the logarithmic source A is present.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarLogBF

def profile (A B ell z : ℝ) := A*(log z-log ell)+B
def completed (A B ell H z : ℝ) :=
  (H^2-z^2)*A^2/z+3*z*(profile A B ell z)^2
def localTail (A B ell z : ℝ) :=
  z^2*(-A^2/2+3/2*((profile A B ell z)^2-A*profile A B ell z+A^2/2))
def primitive (A B ell H z : ℝ) :=
  H^2*A^2*(log z-log ell)+localTail A B ell z
def subtraction (A ell H ε : ℝ) := H^2*A^2*(log ell-log ε)
def finitePart (A B ell H : ℝ) := primitive A B ell H H
def weightedProfile (A B ell z : ℝ) := A*(z*log z)+z*(B-A*log ell)

theorem weighted_identity (A B ell z : ℝ) :
    z*profile A B ell z=weightedProfile A B ell z := by unfold profile weightedProfile; ring

theorem weighted_continuous (A B ell : ℝ) : Continuous (weightedProfile A B ell) :=
  (Real.continuous_mul_log.const_mul A).add (continuous_id.mul_const _)

theorem profile_jet (A B ell : ℝ) {z : ℝ} (zp : 0<z) :
    HasDerivAt (profile A B ell) (A/z) z := by
  apply ((((hasDerivAt_log zp.ne').sub_const (log ell)).const_mul A).add_const B).congr_deriv
  simp [div_eq_mul_inv]

theorem tail_continuous (A B ell : ℝ) : Continuous (localTail A B ell) := by
  let w:=weightedProfile A B ell
  have eq : localTail A B ell=fun z=> -(z*A)^2/2+3/2*((w z)^2-A*z*w z+(z*A)^2/2) := by
    funext z; dsimp only [w]; rw [←weighted_identity]; unfold localTail; ring
  rw [eq]
  have hw : Continuous w := weighted_continuous _ _ _
  fun_prop

theorem tail_vanishes (A B ell : ℝ) :
    Tendsto (localTail A B ell) (𝓝[>] 0) (𝓝 0) := by
  simpa [localTail] using (tail_continuous A B ell).continuousAt.continuousWithinAt.tendsto
    (x:=0) (s:=Ioi (0:ℝ))

theorem primitive_jet (A B ell H : ℝ) {z : ℝ} (zp : 0<z) :
    HasDerivAt (primitive A B ell H) (completed A B ell H z) z := by
  have U:=profile_jet A B ell zp
  have V:=hasDerivAt_id' z
  have hlog:=((hasDerivAt_log zp.ne').sub_const (log ell)).const_mul (H^2*A^2)
  have harg:=(((U.fun_pow 2).fun_sub (U.const_mul A)).add_const (A^2/2)).const_mul (3/2:ℝ)
  have ht:=(V.fun_pow 2).fun_mul (harg.const_add (-A^2/2))
  apply (hlog.fun_add ht).congr_deriv
  unfold completed; field_simp [zp.ne'] <;> ring

theorem at_cutoff (A B ell : ℝ) {H ε : ℝ} (ep : 0<ε) (cap : ε≤H) :
    (∫z in ε..H,completed A B ell H z)-subtraction A ell H ε=
      finitePart A B ell H-localTail A B ell ε := by
  have cont : ContinuousOn (completed A B ell H) (Icc ε H) := by
    unfold completed profile
    have ne : ∀x∈Icc ε H,x≠0 := fun x h=>(ep.trans_le h.1).ne'
    have lg : ContinuousOn log (Icc ε H) :=
      fun x h=>(continuousAt_log (ne x h)).continuousWithinAt
    fun_prop (disch := aesop)
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=ε) (b:=H)
    (fun z hz=>primitive_jet A B ell H (ep.trans_le (uIcc_of_le cap ▸ hz).1))
    (cont.intervalIntegrable_of_Icc cap)
  rw [T]; unfold finitePart primitive subtraction; ring

theorem renormalized_limit (A B ell : ℝ) {H : ℝ} (hp : 0<H) :
    Tendsto (fun ε=>(∫z in ε..H,completed A B ell H z)-subtraction A ell H ε)
      (𝓝[>] 0) (𝓝 (finitePart A B ell H)) := by
  have T:=(tail_vanishes A B ell).const_sub (finitePart A B ell H)
  rw [sub_zero] at T
  apply T.congr'; filter_upwards [Ioo_mem_nhdsGT hp] with ε e
  exact (at_cutoff A B ell e.1 e.2.le).symm

/-- Keeping the physical field fixed mixes the nonlog coefficient with
the logarithmic source. -/
theorem profile_rescale (A B : ℝ) {ell c : ℝ} (lp : 0<ell) (cp : 0<c) :
    profile A (B+A*log c) (c*ell)=profile A B ell := by
  funext z; unfold profile; rw [log_mul cp.ne' lp.ne']; ring

/-- The finite part changes by the universal local scale anomaly. -/
theorem scale_anomaly (A B H : ℝ) {ell c : ℝ} (lp : 0<ell) (cp : 0<c) :
    finitePart A (B+A*log c) (c*ell) H=
      finitePart A B ell H-H^2*A^2*log c := by
  unfold finitePart primitive localTail
  rw [profile_rescale A B lp cp,log_mul cp.ne' lp.ne']; ring

theorem sourceless (B ell H : ℝ) : finitePart 0 B ell H=3/2*H^2*B^2 := by
  unfold finitePart primitive localTail profile; ring

theorem no_log_subtraction (ell H ε : ℝ) : subtraction 0 ell H ε=0 := by simp [subtraction]

#print axioms renormalized_limit
#print axioms scale_anomaly
end AdS4CFT3.ScalarLogBF
