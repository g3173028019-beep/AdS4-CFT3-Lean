import AdS4CFT3.DiskQESAngularInfiniteCubicMeanPhysicalGraph
import AdS4CFT3.DiskQESAngularInfiniteCubicRimSuppression

/-!
# The actual geometric zero mode has no UV cubic normalizable coefficient

The common homogeneous rim strip makes the true infinite
mixed nonlinear radial current O(t⁴). Dividing its
genuine angular mean by p≈t^{-2} gives the actual regular
zero-mode slope O(t⁶), and its anchored primitive is
O(t⁷). In particular the standard boundary t³
normalizable coefficient of this pure geometric zero mode
vanishes. This is an actual UV consequence of the
physical infinite mixed-frequency graph, not a formal
symmetry truncation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT

def infiniteCubicMeanUVEnvelope (a b : ℝ) (M : ℕ→ℝ) :=
  infiniteRimQuadEnvelope a b M*infiniteRimRadialEnvelope a b M/(1-b^2)

theorem actual_mean_cubic_uv_slope_sixth {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    |actualCubicMeanSlope (infiniteClosedGraph n α j) t| ≤ infiniteCubicMeanUVEnvelope a b M*t^6 := by
  let h:=infiniteClosedGraph n α j
  let Q:=infiniteRimQuadEnvelope a b M
  let R:=infiniteRimRadialEnvelope a b M
  have B1:b<1:=H.middle.trans_lt H.axis_interior
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have G:0<1-t^2:=Renyi.Disk.gap X.1.le X.2
  have Gb:0<1-b^2:=Renyi.Disk.gap H.rim_positive.le B1
  have R0:0≤R:=mul_nonneg (tsum_nonneg H.smooth.amplitude_nonneg)
    (rim_mode_slope_envelope_nonneg H.smooth.uniform.gap H.rim_positive B1)
  have Q0:0≤Q:=by unfold Q infiniteRimQuadEnvelope;exact div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) Gb.le)) (by norm_num)
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun φ=>physicalCubicRadialCurrent h t φ) (C:=Q*R*t^4) (fun φ _=>by
      rw [Real.norm_eq_abs]
      exact (infinite_rim_cubic_current_decay H α T φ).1)
  rw [sub_zero,abs_of_nonneg (by positivity : 0≤2*π),Real.norm_eq_abs] at E
  have L:|actualCubicMeanCurrent h t|≤Q*R*t^4:=by
    unfold actualCubicMeanCurrent
    rw [abs_div,abs_of_pos two_pi_pos]
    exact (div_le_iff₀ two_pi_pos).mpr E
  unfold actualCubicMeanSlope infiniteCubicMeanUVEnvelope
  have P:0<radialWeight t:=div_pos (ang_pos X) (sq_pos_of_pos T.1)
  rw [abs_div,abs_of_pos P]
  calc
    _≤Q*R*t^4/radialWeight t:=div_le_div_of_nonneg_right L (div_nonneg G.le (sq_nonneg _))
    _=Q*R*t^6/(1-t^2):=by unfold radialWeight ang;field_simp [T.1.ne',G.ne'] <;>ring
    _≤Q*R*t^6/(1-b^2):=div_le_div_of_nonneg_left (by positivity) Gb
      (by nlinarith only [(sq_le_sq₀ T.1.le H.rim_positive.le).mpr T.2])
    _=_:=by ring

theorem actual_mean_cubic_uv_height_seventh {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) b):
    |actualCubicMeanPrimitive (infiniteClosedGraph n α j) t| ≤ infiniteCubicMeanUVEnvelope a b M*t^7 := by
  let h:=infiniteClosedGraph n α j
  let K:=infiniteCubicMeanUVEnvelope a b M
  have B1:b<1:=H.middle.trans_lt H.axis_interior
  have Gb:0<1-b^2:=Renyi.Disk.gap H.rim_positive.le B1
  have R0:0 ≤ infiniteRimRadialEnvelope a b M:=mul_nonneg (tsum_nonneg H.smooth.amplitude_nonneg)
    (rim_mode_slope_envelope_nonneg H.smooth.uniform.gap H.rim_positive B1)
  have Q0:0 ≤ infiniteRimQuadEnvelope a b M:=by unfold infiniteRimQuadEnvelope;exact div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) Gb.le)) (by norm_num)
  have K0:0≤K:=div_nonneg (mul_nonneg Q0 R0) Gb.le
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (f:=diskCubicMeanSlope h)
    (C:=K*t^6) (fun x X=>by
      rw [uIoc_of_le T.1] at X
      have P:x∈Ioc (0:ℝ) b:=⟨X.1,X.2.trans T.2⟩
      rw [disk_cubic_mean_slope_on_chart h ⟨X.1,P.2.trans_lt B1⟩,Real.norm_eq_abs]
      exact (actual_mean_cubic_uv_slope_sixth H α P).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X.1.le X.2 6) K0))
  rw [sub_zero,abs_of_nonneg T.1,Real.norm_eq_abs] at E
  unfold actualCubicMeanPrimitive infinitePhysicalClamp
  rw [min_eq_right (T.2.trans B1.le),max_eq_right T.1]
  exact E.trans_eq (by ring)

theorem actual_mean_cubic_uv_normalizable_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    Tendsto (fun t:ℝ=>actualCubicMeanPrimitive (infiniteClosedGraph n α j) t/t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have L:Tendsto (fun t:ℝ=>infiniteCubicMeanUVEnvelope a b M*t^4) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:Continuous (fun t:ℝ=>infiniteCubicMeanUVEnvelope a b M*t^4):=by fun_prop
    simpa using E.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi 0)
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsGT H.rim_positive] with t T
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos T.1 _)]
  exact ((div_le_div_of_nonneg_right (actual_mean_cubic_uv_height_seventh H α ⟨T.1.le,T.2.le⟩) (pow_nonneg T.1.le 3))).trans_eq
    (by field_simp [T.1.ne'] <;>ring)

#print axioms actual_mean_cubic_uv_normalizable_zero
end AdS4CFT3.DiskQES.Angular
