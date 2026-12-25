import AdS4CFT3.ThermalHairCoupledFrequencyFlux
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LHopital

/-!
# Anchoring ingoing time at the physical AdS boundary

In contrast to its logarithmic divergence at a nonextremal future
horizon, the optical coordinate has a finite boundary value. In the
unit boundary clock with DF/r²→1, the difference from this constant
is precisely 1/r to first order. Logarithmic BF boundary traces may
therefore use the same physical time with a fixed origin shift.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}

def qCharBoundaryTime (R : ℝ) (D F : ℝ→ℝ) : ℝ := limUnder atTop (qArealTortoise R D F)

lemma qChar_optical_uv_slope (A : QBFStabilityReference R μ D F U f z) :
    Tendsto (fun r=>r^2/qArealSpeed D F r) atTop (𝓝 1) := by
  have Z:=(qAreal_speed_boundary A).inv₀ one_ne_zero
  simpa only [inv_div,inv_one] using Z

lemma qChar_clock_tail_integrable (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) :
    ∃ b : ℝ,R<b ∧ IntegrableOn (fun r=>(qArealSpeed D F r)⁻¹) (Ioi b) := by
  have E:∀ᶠ r in atTop,R<r ∧ r^2/qArealSpeed D F r<2:= (eventually_gt_atTop R).and
    ((qChar_optical_uv_slope A).eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2)))
  obtain ⟨b,h⟩:=eventually_atTop.mp E
  have h0:=h b le_rfl
  have bp:=N.radius.trans h0.1
  have I:=((integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) bp).const_mul 2)
  have C:=N.continuous.inv₀ (fun r p=>(N.positive r p).ne')
  refine ⟨b,h0.1,I.mono' ((C.mono (fun _ q=>h0.1.trans q)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r p
  have sr:=h r (show b≤r from p.le)
  have pr:=N.radius.trans sr.1
  have ps:=N.positive r sr.1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ps.le)]
  have rr : r^(-2:ℝ)=(r^2)⁻¹:=by rw [Real.rpow_neg pr.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [rr]
  suffices H : r^2*(qArealSpeed D F r)⁻¹≤2 by
    change (qArealSpeed D F r)⁻¹≤2*(r^2)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos pr)).mpr
    simpa [mul_comm] using H
  simpa [div_eq_mul_inv] using sr.2.le

theorem qChar_clock_boundary (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) :
    Tendsto (qArealTortoise R D F) atTop (𝓝 (qCharBoundaryTime R D F)) := by
  obtain ⟨b,B,I⟩:=qChar_clock_tail_integrable N A
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun _ p=>qArealTortoise_jet N (B.trans p)) I

theorem qChar_boundary_optical_tail (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) :
    Tendsto (fun r=>r*(qCharBoundaryTime R D F-qArealTortoise R D F r)) atTop (𝓝 1) := by
  have n:=qChar_clock_boundary N A
  have h1:∀ᶠ r in atTop,HasDerivAt (fun x=>qCharBoundaryTime R D F-qArealTortoise R D F x)
      (-(qArealSpeed D F r)⁻¹) r:= (eventually_gt_atTop R).mono (fun r p=>(qArealTortoise_jet N p).const_sub _)
  have h2:∀ᶠ r : ℝ in atTop,HasDerivAt (fun x=>x⁻¹) (-(r^2)⁻¹) r:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r p; exact (hasDerivAt_inv p.ne').congr_deriv (by ring)
  have h3:∀ᶠ r : ℝ in atTop,-(r^2)⁻¹≠0:= (eventually_gt_atTop (0:ℝ)).mono (fun r p=>neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ p.ne')))
  have h4:Tendsto (fun r=>qCharBoundaryTime R D F-qArealTortoise R D F r) atTop (𝓝 0):=by simpa using n.const_sub (qCharBoundaryTime R D F)
  have h5:Tendsto (fun r=>(-(qArealSpeed D F r)⁻¹)/(-(r^2)⁻¹)) atTop (𝓝 1):=by
    simpa only [neg_div_neg_eq,inv_div_inv] using qChar_optical_uv_slope A
  have T:=HasDerivAt.lhopital_zero_atTop h1 h2 h3 h4 tendsto_inv_atTop_zero h5
  apply T.congr'; filter_upwards with r; simp [div_eq_mul_inv,mul_comm]

theorem qChar_boundary_log_clock (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z) (n : ℕ) :
    Tendsto (fun r=>(qCutScaleLog μ r)^n*(qCharBoundaryTime R D F-qArealTortoise R D F r)) atTop (𝓝 0) := by
  have L:=(bf_log_pow_over_r A.scale n).mul (qChar_boundary_optical_tail N A)
  rw [zero_mul] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p; field_simp [p.ne']

#print axioms qChar_boundary_optical_tail
#print axioms qChar_boundary_log_clock
end
end AdS4CFT3.Scalar.Thermal
