import AdS4CFT3.BulkScalarUnitarityEdge
import AdS4CFT3.BulkScalarPacketBFDataProcessing

/-!
# A common planar regulator at d=1/2

The positive Hamiltonian after the Hardy surface term has a logarithmic
rather than power-law UV growth. Normalize by −log epsilon and derive a
bound uniform in the transverse position, including rays collapsed by
the regulator. This makes the actual disk integral and its coefficient
accessible without exchanging limits formally.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket.UnitarityEdge
open BulkBallGravity

def logDepth (ε : ℝ) := -log ε
def logRatio (U : CauchyData) (H : ℝ) (q : Plane) (ε : ℝ) :=
  squareRay U (1/2) H ε q/logDepth ε

theorem depth_grows : Tendsto logDepth (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem ray_anomaly (U : CauchyData) {H : ℝ} (hp : 0<H) (q : Plane)
    (D : DifferentiableAt ℝ (bracket U (1/2) H q) 0) :
    Tendsto (logRatio U H q) (𝓝[>] 0) (𝓝 (coefficient U H q)) := by
  have I : Tendsto (fun ε=>(logDepth ε)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp depth_grows
  have T:=((edge_limit U hp (by norm_num : 0<(1:ℝ)) q D).mul I).const_add (coefficient U H q)
  rw [mul_zero,add_zero] at T; apply T.congr'
  filter_upwards [self_mem_nhdsWithin,depth_grows.eventually_gt_atTop 0] with ε (ep:0<ε) pos
  change coefficient U H q+subtracted U H 1 q ε*(logDepth ε)⁻¹=logRatio U H q ε
  unfold subtracted logRatio; rw [cutoff_all_weights U (1/2) hp.le ep q,log_div one_ne_zero ep.ne',log_one,zero_sub]
  change coefficient U H q+(squareRay U (1/2) H ε q-coefficient U H q*logDepth ε)*(logDepth ε)⁻¹=_
  field_simp [pos.ne'] <;> ring

theorem ratio_empty (U : CauchyData) (q : Plane) (ε : ℝ) : logRatio U 0 q ε=0 := by
  simp [logRatio,squareRay,bottom,min_eq_right (le_max_right ε 0)]

theorem unitarity_finite_plane (U : CauchyData) {L R ε : ℝ} (lp : 0<L) (rp : 0<R) (ep : 0<ε) (a b : ℝ) :
    finiteHamiltonian U L R (1/2) a b ε=normalization L R*∫q in span a b R,squareRay U (1/2) (capHeight a b R q) ε q := by
  let h:=capHeight a b R
  have E (q:Plane) : rawRay U (1/2) (h q) ε q=squareRay U (1/2) (h q) ε q-planeFlux U (1/2) (h q) ε q := by
    have non : 0≤h q := height_nonnegative a b R q
    have T:=cutoff_all_weights U (1/2) non ep q
    rw [actual_cut_plane U (1/2) non ep.le q] at T; linarith only [T]
  have S:=cutoff_ray_cont U (1/2) a b R ep
  have F:=plane_flux_cont U (1/2) R a b ε
  have K : IsCompact (span a b R) := isCompact_Icc
  unfold finiteHamiltonian regulatedCurrent counterterm
  simp_rw [current_equals_ray U lp rp ep (1/2) a b]
  change (∫q in span a b R,normalization L R*rawRay U (1/2) (h q) ε q)+_=_
  simp_rw [E]; rw [integral_const_mul,integral_sub (S.continuousOn.integrableOn_compact K) (F.continuousOn.integrableOn_compact K)]
  ring

theorem unitarity_ratio_bound (U : CauchyData) {H R C ε : ℝ} (hp : 0≤H) (cap : H≤R) (ep : 0<ε) (Dp : 1≤logDepth ε)
    (cp : 0≤C) (q : Plane) (B : ∀z∈Icc 0 H,bracket U (1/2) H q z≤C) :
    0≤logRatio U H q ε ∧ logRatio U H q ε≤C*(1+|log R|) := by
  by_cases short : H≤ε
  · have w : bottom ε H=H := by simp [bottom,max_eq_left ep.le,min_eq_right short]
    have r : logRatio U H q ε=0 := by simp [logRatio,squareRay,w]
    rw [r]; exact ⟨le_rfl,mul_nonneg cp (by positivity)⟩
  · have eh : ε<H := lt_of_not_ge short
    have Hp:=ep.trans eh
    have w : bottom ε H=ε := by simp [bottom,max_eq_left ep.le,min_eq_left eh.le]
    have I : IntervalIntegrable (fun z:ℝ=>z⁻¹) volume ε H :=
      ContinuousOn.intervalIntegrable_of_Icc eh.le (fun z hz=>(continuousAt_id.inv₀ (ep.trans_le hz.1).ne').continuousWithinAt)
    have S : IntervalIntegrable (squareDensity U (1/2) H q) volume ε H :=
      ContinuousOn.intervalIntegrable_of_Icc eh.le (fun z hz=>(square_at_positive U (1/2) H q (ep.trans_le hz.1)).continuousWithinAt)
    have N:=intervalIntegral.integral_nonneg (μ:=volume) eh.le
      (fun z hz=>alt_square_nonnegative U (by norm_num : 0≤(1/2:ℝ)) q (ep.le.trans hz.1) hz.2)
    have upper:=intervalIntegral.integral_mono_on eh.le S (I.const_mul C) (fun z hz=>by
      change z^(2*(1/2:ℝ)-2)*bracket U (1/2) H q z≤C*z⁻¹
      rw [show 2*(1/2:ℝ)-2=(-1:ℝ) by norm_num,rpow_neg_one,mul_comm C]
      exact mul_le_mul_of_nonneg_left (B z ⟨ep.le.trans hz.1,hz.2⟩) (inv_nonneg.mpr (ep.le.trans hz.1)))
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ep Hp,log_div Hp.ne' ep.ne'] at upper
    have s : 0<logDepth ε := lt_of_lt_of_le zero_lt_one Dp
    unfold logRatio squareRay; rw [w]
    refine ⟨div_nonneg N s.le,(div_le_iff₀ s).mpr ?_⟩
    have T : log H≤|log R| := (log_le_log Hp cap).trans (le_abs_self _)
    have V:=mul_le_mul_of_nonneg_left Dp (abs_nonneg (log R))
    have hlog : log H-log ε≤(1+|log R|)*logDepth ε := by unfold logDepth at *; nlinarith only [T,V]
    exact upper.trans ((mul_le_mul_of_nonneg_left hlog cp).trans_eq (mul_assoc _ _ _).symm)

#print axioms ray_anomaly
#print axioms unitarity_ratio_bound
end AdS4CFT3.ScalarPacket.UnitarityEdge
