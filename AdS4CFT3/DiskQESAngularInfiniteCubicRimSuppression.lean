import AdS4CFT3.DiskQESAngularInfiniteCubicGreenSlices

/-!
# Sharper actual UV suppression of the infinite mixed cubic source

A frequency-uniform bounded energy is not the full UV
statement. The genuine regular leading radial slope is
O(t²) uniformly in all modes, and the absolute summable
phase angular slope is O(t³), using the inverse-square
frequency cubic height estimate. Thus the full nonradial
quadratic density is O(t²), the nonlinear multiplier is
O(t⁴), and the actual nonlinear radial/angular currents
are respectively O(t⁴)/O(t⁵). These are the physical
endpoint estimates required to construct regular positive
and zero mixed-mode correcting responses.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def infiniteRimRadialEnvelope (a b : ℝ) (M : ℕ→ℝ) :=
  (∑'i,M i)*rimModeSlopeEnvelope a b

def infiniteRimAngularEnvelope (a : ℝ) (M : ℕ→ℝ) := (∑'i,M i)/a

def infiniteRimQuadEnvelope (a b : ℝ) (M : ℕ→ℝ) :=
  ((infiniteRimRadialEnvelope a b M)^2+(infiniteRimAngularEnvelope a M)^2/(1-b^2))/2

theorem infinite_rim_radial_true_gradient_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioc (0:ℝ) b) (φ : ℝ):
    |graphRadial (infiniteClosedGraph n α j) t φ| ≤ infiniteRimRadialEnvelope a b M*t^2 := by
  have B1:b<1:=H.middle.trans_lt H.axis_interior
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  let D:=rimModeSlopeEnvelope a b*t^2
  let f:=fun i=>realModeR (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
  have L (i:ℕ):‖f i‖≤M i*D:=by
    unfold f realModeR
    rw [Real.norm_eq_abs,abs_mul]
    have E:=actual_mode_rim_slope_uniform_bound (H.smooth.uniform.positive i) (H.smooth.uniform.source i)
      H.smooth.uniform.gap H.rim_positive B1 H.rim_inner (H.smooth.amplitude_nonneg i)
      (H.smooth.amplitude_bound i) (H.smooth.uniform.rim_gap i) T
    calc
      _≤|deriv (positiveLeadingResponse (n i) (j i)) t| *1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
      _≤M i*D:=by rw [mul_one];exact E.trans_eq (by unfold D;ring)
  have S:Summable (fun i=>‖f i‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) L (H.smooth.amplitude_summable.mul_right D)
  have V:‖∑'i,f i‖≤(∑'i,M i)*D:=(norm_tsum_le_tsum_norm S).trans
    ((S.tsum_le_tsum L (H.smooth.amplitude_summable.mul_right D)).trans_eq tsum_mul_right)
  rw [infinite_closed_radial_eq n α j X φ,infinite_radial_graph_eq H.smooth α X φ]
  unfold infiniteModeR infiniteRimRadialEnvelope
  rw [←Real.norm_eq_abs]
  exact V.trans_eq (by unfold D;ring)

theorem infinite_uv_angular_true_gradient_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    |graphAngular (infiniteClosedGraph n α j) t φ| ≤ infiniteRimAngularEnvelope a M*t^3 := by
  let D:=t^3/a
  let f:=fun i=>realModeA (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
  have A:=H.smooth.uniform.gap
  have L (i:ℕ):‖f i‖≤M i*D:=by
    have N:0<(n i:ℝ):=by exact_mod_cast H.smooth.uniform.positive i
    have N1:1≤(n i:ℝ):=by exact_mod_cast H.smooth.uniform.positive i
    have E:=actual_positive_mode_uniform_cubic_decay (H.smooth.uniform.positive i) (H.smooth.uniform.source i)
      A (H.smooth.amplitude_nonneg i) (H.smooth.amplitude_bound i) (H.smooth.uniform.rim_gap i) t (Ioo_subset_Icc_self T)
    unfold f realModeA
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg N.le]
    calc
      _≤(n i:ℝ)*|positiveLeadingResponse (n i) (j i) t| *1:=mul_le_mul_of_nonneg_left
        (abs_sin_le_one _) (mul_nonneg N.le (abs_nonneg _))
      _≤(n i:ℝ)*(M i/(a*(n i:ℝ)^2)*t^3):=by rw [mul_one];exact mul_le_mul_of_nonneg_left E N.le
      _=M i/(a*(n i:ℝ))*t^3:=by field_simp [A.ne',N.ne'] <;> ring
      _≤M i/a*t^3:=mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (H.smooth.amplitude_nonneg i) A (by nlinarith only [mul_le_mul_of_nonneg_left N1 A.le])) (pow_nonneg T.1.le 3)
      _=_:=by unfold D;ring
  have S:Summable (fun i=>‖f i‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) L (H.smooth.amplitude_summable.mul_right D)
  have V:‖∑'i,f i‖≤(∑'i,M i)*D:=(norm_tsum_le_tsum_norm S).trans
    ((S.tsum_le_tsum L (H.smooth.amplitude_summable.mul_right D)).trans_eq tsum_mul_right)
  rw [infinite_closed_angular_eq n α j T φ,infinite_angular_graph_eq H.smooth α T φ]
  unfold infiniteModeA infiniteRimAngularEnvelope
  rw [←Real.norm_eq_abs]
  exact V.trans_eq (by unfold D;ring)

theorem infinite_rim_actual_quad_decay {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioc (0:ℝ) b) (φ : ℝ):
    fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) (t,φ)≤
      infiniteRimQuadEnvelope a b M*t^2 := by
  let h:=infiniteClosedGraph n α j
  let R:=infiniteRimRadialEnvelope a b M
  let A:=infiniteRimAngularEnvelope a M
  have B1:b<1:=H.middle.trans_lt H.axis_interior
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have R0:0≤R:=mul_nonneg (tsum_nonneg H.smooth.amplitude_nonneg)
    (rim_mode_slope_envelope_nonneg H.smooth.uniform.gap H.rim_positive B1)
  have A0:0≤A:=div_nonneg (tsum_nonneg H.smooth.amplitude_nonneg) H.smooth.uniform.gap.le
  have P:0≤radialWeight t:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  have E:=infinite_rim_radial_true_gradient_bound H α T φ
  have F:=infinite_uv_angular_true_gradient_bound H α X φ
  have E2:(graphRadial h t φ)^2≤(R*t^2)^2:=by
    rw [←sq_abs (graphRadial h t φ)]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg R0 (sq_nonneg _))).mpr E
  have F2:(graphAngular h t φ)^2≤(A*t^3)^2:=by
    rw [←sq_abs (graphAngular h t φ)]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0 (pow_nonneg T.1.le _))).mpr F
  have G:0<1-t^2:=Renyi.Disk.gap X.1.le X.2
  have Gb:0<1-b^2:=Renyi.Disk.gap H.rim_positive.le B1
  have RR:radialWeight t*(graphRadial h t φ)^2≤R^2*t^2:=by
    calc
      _≤radialWeight t*(R*t^2)^2:=mul_le_mul_of_nonneg_left E2 P
      _=R^2*(1-t^2)*t^2:=by unfold radialWeight ang;field_simp [T.1.ne'] <;> ring
      _≤_:=by nlinarith only [mul_nonneg (sq_nonneg R) (sq_nonneg t),sq_nonneg (R*t^2)]
  have AA:angularWeight t*(graphAngular h t φ)^2≤(A^2/(1-b^2))*t^2:=by
    calc
      _≤angularWeight t*(A*t^3)^2:=mul_le_mul_of_nonneg_left F2 W
      _=A^2*t^4/(1-t^2):=by unfold angularWeight ang;field_simp [T.1.ne',G.ne'] <;> ring
      _≤A^2*t^4/(1-b^2):=div_le_div_of_nonneg_left (by positivity) Gb
        (by nlinarith only [(sq_le_sq₀ T.1.le H.rim_positive.le).mpr T.2])
      _≤_:=by
        have V:t^4≤t^2:=by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (pow_le_one₀ T.1.le X.2.le : t^2≤1))]
        have L:=mul_le_mul_of_nonneg_left V (div_nonneg (sq_nonneg A) Gb.le)
        convert L using 1 <;>ring
  unfold fullQuad quadratic measuredGraphR measuredGraphA infiniteRimQuadEnvelope
  change (radialWeight t*(graphRadial h t φ)^2+angularWeight t*(graphAngular h t φ)^2)/2≤(R^2+A^2/(1-b^2))/2*t^2
  linarith only [RR,AA]

theorem infinite_rim_cubic_current_decay {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioc (0:ℝ) b) (φ : ℝ):
    let h:=infiniteClosedGraph n α j
    let R:=infiniteRimRadialEnvelope a b M
    let A:=infiniteRimAngularEnvelope a M
    let Q:=infiniteRimQuadEnvelope a b M
    |physicalCubicRadialCurrent h t φ|≤Q*R*t^4 ∧
    |physicalCubicAngularCurrent h t φ|≤Q*(A/(1-b^2))*t^5 := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  let R:=infiniteRimRadialEnvelope a b M
  let A:=infiniteRimAngularEnvelope a M
  let Q:=infiniteRimQuadEnvelope a b M
  have B1:b<1:=H.middle.trans_lt H.axis_interior
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have G:0<1-t^2:=Renyi.Disk.gap X.1.le X.2
  have Gb:0<1-b^2:=Renyi.Disk.gap H.rim_positive.le B1
  have R0:0≤R:=mul_nonneg (tsum_nonneg H.smooth.amplitude_nonneg)
    (rim_mode_slope_envelope_nonneg H.smooth.uniform.gap H.rim_positive B1)
  have A0:0≤A:=div_nonneg (tsum_nonneg H.smooth.amplitude_nonneg) H.smooth.uniform.gap.le
  have Q0:0≤Q:=by unfold Q infiniteRimQuadEnvelope;exact div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) Gb.le)) (by norm_num)
  have E:=infinite_rim_radial_true_gradient_bound H α T φ
  have F:=infinite_uv_angular_true_gradient_bound H α X φ
  have V:=infinite_rim_actual_quad_decay H α T φ
  have K:cubicWeakMultiplier h (t,φ)≤Q*t^4:=by
    unfold cubicWeakMultiplier
    change t^2*fullQuad (measuredGraphR h) (measuredGraphA h) (t,φ)≤_
    exact (mul_le_mul_of_nonneg_left V (sq_nonneg t)).trans_eq (by ring)
  have K0:0≤cubicWeakMultiplier h (t,φ):=mul_nonneg (sq_nonneg _) (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)
  have LR:|linearRadial h t φ|≤R:=by
    unfold linearRadial
    have P:0≤radialWeight t:=(div_pos (ang_pos X) (sq_pos_of_pos T.1)).le
    rw [abs_mul,abs_of_nonneg P]
    calc
      _≤radialWeight t*(R*t^2):=mul_le_mul_of_nonneg_left E (div_pos (ang_pos X) (sq_pos_of_pos T.1)).le
      _=R*(1-t^2):=by unfold radialWeight ang;field_simp [T.1.ne'] <;> ring
      _≤_:=by nlinarith only [mul_nonneg R0 (sq_nonneg t)]
  have LA:|linearAngular h t φ|≤A/(1-b^2)*t:=by
    unfold linearAngular
    have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos X))).le
    rw [abs_mul,abs_of_nonneg W]
    calc
      _≤angularWeight t*(A*t^3):=mul_le_mul_of_nonneg_left F (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos X))).le
      _=A*t/(1-t^2):=by unfold angularWeight ang;field_simp [T.1.ne',G.ne'] <;> ring
      _≤A*t/(1-b^2):=div_le_div_of_nonneg_left (mul_nonneg A0 T.1.le) Gb
        (by nlinarith only [(sq_le_sq₀ T.1.le H.rim_positive.le).mpr T.2])
      _=_:=by ring
  constructor
  · unfold physicalCubicRadialCurrent
    rw [abs_mul,abs_of_nonneg K0]
    exact (mul_le_mul K LR (abs_nonneg _) (mul_nonneg Q0 (pow_nonneg T.1.le 4))).trans_eq (by ring)
  · unfold physicalCubicAngularCurrent
    rw [abs_mul,abs_of_nonneg K0]
    exact (mul_le_mul K LA (abs_nonneg _) (mul_nonneg Q0 (pow_nonneg T.1.le 4))).trans_eq (by ring)

#print axioms infinite_rim_radial_true_gradient_bound
#print axioms infinite_uv_angular_true_gradient_bound
#print axioms infinite_rim_actual_quad_decay
#print axioms infinite_rim_cubic_current_decay
end AdS4CFT3.DiskQES.Angular
