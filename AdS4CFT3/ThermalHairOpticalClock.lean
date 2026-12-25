import AdS4CFT3.ThermalHairLorentzianConstraints

/-!
# Optical clock for a backreacting areal metric

For a finite-hair black hole the optical speed is E=D F, not F.
The integral of 1/E from a fixed exterior radius defines a genuine
advanced-time coordinate. A finite one-sided normal slope of E and
strict exterior positivity imply that this clock reaches −∞. We do
not assume analytic horizon coefficients or an integrable finite
part of a tortoise logarithm in the hairy geometry.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qArealSpeed (D F : ℝ→ℝ) (r : ℝ) := D r*F r
def qArealTimeWeight (D F : ℝ→ℝ) (r : ℝ) := r^2/qArealSpeed D F r
def qArealTortoise (R : ℝ) (D F : ℝ→ℝ) (r : ℝ) := ∫ x in R+1..r,(qArealSpeed D F x)⁻¹

structure QArealOpticalEnd (R : ℝ) (D F : ℝ→ℝ) : Prop where
  radius : 0<R
  positive : ∀ r, R<r → 0<qArealSpeed D F r
  continuous : ContinuousOn (qArealSpeed D F) (Ioi R)
  normal : ∃ k : ℝ, Tendsto (fun r=>qArealSpeed D F r/(r-R)) (𝓝[>]R) (𝓝 k)

variable {R : ℝ} {D F : ℝ→ℝ}

lemma qArealTortoise_jet (A : QArealOpticalEnd R D F) {r : ℝ} (U : R<r) :
    HasDerivAt (qArealTortoise R D F) (qArealSpeed D F r)⁻¹ r := by
  have C : ContinuousOn (fun x=>(qArealSpeed D F x)⁻¹) (Ioi R) :=
    A.continuous.inv₀ (fun r p=>(A.positive r p).ne')
  apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (Ioi_mem_nhds U))
  · apply (C.mono ?_).intervalIntegrable
    intro y h; exact lt_of_lt_of_le (lt_min (by linarith : R<R+1) U) h.1
  · exact ⟨Ioi R,Ioi_mem_nhds U,C.aestronglyMeasurable measurableSet_Ioi⟩

lemma qArealTimeWeight_cont (A : QArealOpticalEnd R D F) : ContinuousOn (qArealTimeWeight D F) (Ioi R) :=
  (continuousOn_id.pow 2).div A.continuous (fun r p=>(A.positive r p).ne')

lemma qArealTimeWeight_pos (A : QArealOpticalEnd R D F) {r : ℝ} (p : R<r) : 0<qArealTimeWeight D F r :=
  div_pos (sq_pos_of_pos (A.radius.trans p)) (A.positive r p)

lemma qArealTip_offset (R : ℝ) : Tendsto (fun r=>r-R) (𝓝[>]R) (𝓝[>]0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have I:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨by simpa using I.sub_const R,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r h using sub_pos.mpr (show R<r from h)

lemma QArealOpticalEnd.tip_zero (A : QArealOpticalEnd R D F) :
    Tendsto (qArealSpeed D F) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨k,K⟩:=A.normal
  have B:=K.mul (tendsto_nhdsWithin_iff.mp (qArealTip_offset R)).1
  rw [mul_zero] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with r p using div_mul_cancel₀ _ (sub_pos.mpr (show R<r from p)).ne'

theorem qArealTortoise_tip (A : QArealOpticalEnd R D F) :
    Tendsto (qArealTortoise R D F) (𝓝[>]R) atBot := by
  obtain ⟨k,K⟩:=A.normal
  let c:=|k|+1
  have C:0<c:=by dsimp [c]; positivity
  have B:∀ᶠ r : ℝ in 𝓝[>]R,qArealSpeed D F r/(r-R)<c:=
    K.eventually (Iio_mem_nhds (show k<c by dsimp [c]; linarith [le_abs_self k]))
  obtain ⟨d,hd,B⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp B
  let y (r : ℝ):=qArealTortoise R D F r-c⁻¹*Real.log (r-R)
  have J (r : ℝ) (p : R<r):HasDerivAt y ((qArealSpeed D F r)⁻¹-c⁻¹*(r-R)⁻¹) r:=by
    have L:HasDerivAt (fun x : ℝ=>Real.log (x-R)) ((r-R)⁻¹) r:=by
      simpa [one_div] using (((hasDerivAt_id' r).sub_const R).log (sub_pos.mpr p).ne')
    exact (qArealTortoise_jet A p).sub (L.const_mul _)
  have M : MonotoneOn y (Ioc R d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc R d)
    · exact fun r p=>(J r p.1).continuousAt.continuousWithinAt
    · exact fun r p=>(J r (interior_subset p).1).differentiableAt.differentiableWithinAt
    · intro r p; have h:=interior_subset p; rw [(J r h.1).deriv]
      have E:qArealSpeed D F r<c*(r-R):=(div_lt_iff₀ (sub_pos.mpr h.1)).mp (B h)
      rw [←mul_inv,sub_nonneg]; exact (inv_anti₀ (A.positive r h.1) E.le)
  have L:=((Real.tendsto_log_nhdsGT_zero.comp (qArealTip_offset R)).const_mul_atBot (inv_pos.mpr C)).atBot_add
    (tendsto_const_nhds (x:=y d))
  apply tendsto_atBot_mono' _ ?_ L
  filter_upwards [Ioo_mem_nhdsGT hd] with r p
  have e:=M ⟨p.1,p.2.le⟩ ⟨hd,le_rfl⟩ p.2.le
  dsimp [y,Function.comp_def] at e ⊢; linarith

#print axioms qArealTortoise_tip
end
end AdS4CFT3.Scalar.Thermal
