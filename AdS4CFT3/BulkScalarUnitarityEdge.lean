import AdS4CFT3.BulkScalarAlternateDisk
import Mathlib.Analysis.Calculus.DSlope

/-!
# At the CFT₃ scalar unitarity endpoint the disk energy gains a logarithm

At d=1/2, m²L²=−5/4, the positive-weight power becomes z⁻¹.
This is **not** the double-root BF logarithm at d=3/2. Even an
ordinary smooth coefficient field produces the logarithm. The exact
coefficient is a positive local quadratic in the boundary Cauchy jets.
Theorems use the genuine bare stress and its finite-cutoff Hardy face.
No singleton boundary theory or further choice of counterterm is
asserted.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket.UnitarityEdge
open BulkBallGravity

theorem cutoff_all_weights (U : CauchyData) (d : ℝ) {H ε : ℝ} (H0 : 0≤H) (ep : 0<ε) (q : Plane) :
    rawRay U d H ε q+faceFlux U d H q (bottom ε H)=squareRay U d H ε q := by
  by_cases zero : H=0
  · simp [zero,rawRay,squareRay,faceFlux,bottom,ep.le]
  have hp:=lt_of_le_of_ne H0 (Ne.symm zero)
  let w:=bottom ε H
  have wp : 0<w := lt_min (ep.trans_le (le_max_left _ _)) hp
  have wh : w≤H := min_le_right _ _
  have M : IntervalIntegrable (rawDensity U d H q) volume w H :=
    ContinuousOn.intervalIntegrable_of_Icc wh (fun z hz=>(alt_raw_cont U q (wp.trans_le hz.1)).continuousWithinAt)
  have S : IntervalIntegrable (squareDensity U d H q) volume w H :=
    ContinuousOn.intervalIntegrable_of_Icc wh (fun z hz=>(square_at_positive U d H q (wp.trans_le hz.1)).continuousWithinAt)
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=H) (fun z hz=>by
    rw [uIcc_of_le wh] at hz; exact compact_flux_deriv U d H q (wp.trans_le hz.1)) (M.sub S)
  have F : hardyFlux d H (field U d q) w=faceFlux U d H q w := normalizable_hardy_flux d H _ wp
  rw [intervalIntegral.integral_sub M S,cap_flux_zero,F,zero_sub] at K
  change (∫z in w..H,rawDensity U d H q z)+faceFlux U d H q w=∫z in w..H,squareDensity U d H q z
  linarith only [K]

def coefficient (U : CauchyData) (H : ℝ) (q : Plane) := bracket U (1/2) H q 0

theorem boundary_quadratic (U : CauchyData) (H : ℝ) (q : Plane) :
    coefficient U H q=H^2*((U.vel (q,0))^2+(U.direction eX (q,0))^2+
      (U.direction eY (q,0))^2+(U.direction eZ (q,0))^2)+(U.amp (q,0))^2 := by
  unfold coefficient bracket horizontalTerms; ring

theorem null_boundary_iff (U : CauchyData) {H : ℝ} (hp : 0<H) (q : Plane) :
    coefficient U H q=0 ↔ U.amp (q,0)=0 ∧ U.vel (q,0)=0 ∧ U.direction eX (q,0)=0 ∧
      U.direction eY (q,0)=0 ∧ U.direction eZ (q,0)=0 := by
  rw [boundary_quadratic]
  constructor
  · intro h
    have A:=add_eq_zero_iff_of_nonneg (mul_nonneg (sq_nonneg H) (by positivity)) (sq_nonneg _) |>.mp h
    have K:=(mul_eq_zero.mp A.1).resolve_left (sq_pos_of_pos hp).ne'
    refine ⟨sq_eq_zero_iff.mp A.2,?_,?_,?_,?_⟩ <;> apply sq_eq_zero_iff.mp <;>
      nlinarith only [K,sq_nonneg (U.vel (q,0)),sq_nonneg (U.direction eX (q,0)),
        sq_nonneg (U.direction eY (q,0)),sq_nonneg (U.direction eZ (q,0))]
  · rintro ⟨u,v,x,y,z⟩; simp [u,v,x,y,z]

def edgeRemainder (U : CauchyData) (H : ℝ) (q : Plane) := dslope (bracket U (1/2) H q) 0

theorem remainder_cont (U : CauchyData) (H : ℝ) (q : Plane)
    (D : DifferentiableAt ℝ (bracket U (1/2) H q) 0) : Continuous (edgeRemainder U H q) := by
  have C : Continuous (bracket U (1/2) H q) := bracket_cont U (1/2) continuous_const continuous_const continuous_id
  apply continuous_iff_continuousAt.mpr; intro z; by_cases Z : z=0
  · subst z; exact continuousAt_dslope_same.mpr D
  · exact (continuousAt_dslope_of_ne Z).mpr C.continuousAt

theorem separate_pole (U : CauchyData) (H : ℝ) (q : Plane) {z : ℝ} (Z : 0<z) :
    squareDensity U (1/2) H q z=coefficient U H q*z⁻¹+edgeRemainder U H q z := by
  change z^(2*(1/2:ℝ)-2)*bracket U (1/2) H q z=_
  rw [show 2*(1/2:ℝ)-2=(-1:ℝ) by norm_num,rpow_neg_one]
  have K:=sub_smul_dslope (bracket U (1/2) H q) 0 z
  simp only [sub_zero,smul_eq_mul] at K
  unfold coefficient edgeRemainder; field_simp [Z.ne']; linarith only [K]

def subtracted (U : CauchyData) (H ell : ℝ) (q : Plane) (ε : ℝ) :=
  rawRay U (1/2) H ε q+faceFlux U (1/2) H q (bottom ε H)-coefficient U H q*log (ell/ε)

def finiteValue (U : CauchyData) (H ell : ℝ) (q : Plane) :=
  coefficient U H q*log (H/ell)+∫z in (0:ℝ)..H,edgeRemainder U H q z

theorem exact_edge_cut (U : CauchyData) {H ell ε : ℝ} (ep : 0<ε) (cap : ε≤H) (lp : 0<ell) (q : Plane)
    (D : DifferentiableAt ℝ (bracket U (1/2) H q) 0) :
    subtracted U H ell q ε=coefficient U H q*log (H/ell)+∫z in ε..H,edgeRemainder U H q z := by
  have hp:=ep.trans_le cap
  have I : IntervalIntegrable (fun z:ℝ=>z⁻¹) volume ε H :=
    ContinuousOn.intervalIntegrable_of_Icc cap (fun z hz=>(continuousAt_id.inv₀ (ep.trans_le hz.1).ne').continuousWithinAt)
  have C:=remainder_cont U H q D
  unfold subtracted; rw [cutoff_all_weights U (1/2) hp.le ep q]
  have cut : bottom ε H=ε := by simp [bottom,max_eq_left ep.le,min_eq_left cap]
  unfold squareRay; rw [cut]
  have E : (∫z in ε..H,squareDensity U (1/2) H q z)=
      (∫z in ε..H,coefficient U H q*z⁻¹)+(∫z in ε..H,edgeRemainder U H q z) := by
    rw [←intervalIntegral.integral_add (I.const_mul _) (C.intervalIntegrable ..)]
    apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le cap] at hz
    exact separate_pole U H q (ep.trans_le hz.1)
  rw [E,intervalIntegral.integral_const_mul,integral_inv_of_pos ep hp,
    log_div hp.ne' ep.ne',log_div lp.ne' ep.ne',log_div hp.ne' lp.ne']; ring

theorem edge_limit (U : CauchyData) {H ell : ℝ} (hp : 0<H) (lp : 0<ell) (q : Plane)
    (D : DifferentiableAt ℝ (bracket U (1/2) H q) 0) :
    Tendsto (subtracted U H ell q) (𝓝[>] 0) (𝓝 (finiteValue U H ell q)) := by
  have C:=remainder_cont U H q D
  have P:=intervalIntegral.continuous_primitive (fun a b=>C.intervalIntegrable a b (μ:=volume)) H
  have T:=P.neg.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  change Tendsto (fun ε=> -(∫z in H..ε,edgeRemainder U H q z)) (𝓝[>] 0)
    (𝓝 (-(∫z in H..0,edgeRemainder U H q z))) at T
  simp_rw [←intervalIntegral.integral_symm] at T
  apply (T.const_add (coefficient U H q*log (H/ell))).congr'
  filter_upwards [Ioo_mem_nhdsGT hp] with ε ep using (exact_edge_cut U ep.1 ep.2.le lp q D).symm

theorem edge_scale (U : CauchyData) {H ell c : ℝ} (hp : 0<H) (lp : 0<ell) (cp : 0<c) (q : Plane) :
    finiteValue U H (c*ell) q=finiteValue U H ell q-coefficient U H q*log c := by
  unfold finiteValue; rw [log_div hp.ne' (mul_pos cp lp).ne',log_div hp.ne' lp.ne',log_mul cp.ne' lp.ne']; ring

#print axioms edge_limit
#print axioms edge_scale
end AdS4CFT3.ScalarPacket.UnitarityEdge
