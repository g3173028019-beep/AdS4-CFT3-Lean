import AdS4CFT3.BulkScalarAlternateRay
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# A uniform near-boundary estimate across the entire RT hemisphere

The cost of removing the common absolute cutoff ε for all transverse
fibers at once is at most C ε^(2Δ−1)/(2Δ−1). In particular the actual
threshold for this argument is the CFT₃ scalar unitarity bound 1/2,
not 1 or 3/2. At the edge of the disk fibers can collapse, so uniformity
in the height is essential; it is not a separately chosen ray cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

theorem max_height {R : ℝ} (rp : 0≤R) (a b : ℝ) (q : Plane) : capHeight a b R q≤R := by
  unfold capHeight; apply (sqrt_le_iff).mpr; refine ⟨rp,?_⟩
  unfold baseGap; nlinarith only [sq_nonneg (q.1-a),sq_nonneg (q.2-b)]

theorem bracket_bound (U : CauchyData) (d a b : ℝ) {R : ℝ} (rp : 0≤R) :
    ∃C:ℝ,0≤C ∧ ∀q∈span a b R,∀z∈Icc 0 (capHeight a b R q),bracket U d (capHeight a b R q) q z≤C := by
  let S:=(span a b R) ×ˢ Icc 0 R
  have K : IsCompact S := (show IsCompact (span a b R) from isCompact_Icc).prod isCompact_Icc
  let bnd (p:Point):=bracket U d (capHeight a b R p.1) p.1 p.2
  have Z : Continuous bnd := bracket_cont U d ((height_cont a b R).comp continuous_fst) continuous_fst continuous_snd
  obtain ⟨C,hC⟩:=K.exists_bound_of_continuousOn Z.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩; intro q hq z hz
  have h : (q,z)∈S := ⟨hq,hz.1,hz.2.trans (max_height rp a b q)⟩
  exact (le_abs_self (bnd (q,z))).trans ((hC _ h).trans (le_max_left _ _))

theorem layer_integral (U : CauchyData) {d H C w : ℝ} (D : 1/2<d) (q : Plane)
    (h : 0≤w) (hH : w≤H) (B : ∀z∈Icc 0 H,bracket U d H q z≤C) :
    0≤(∫z in (0:ℝ)..w,squareDensity U d H q z) ∧
      (∫z in (0:ℝ)..w,squareDensity U d H q z)≤C*w^(2*d-1)/(2*d-1) := by
  have exp : -1<2*d-2 := by linarith
  have A:=alt_integrable U D H q 0 w
  have I : IntervalIntegrable (fun z:ℝ=>z^(2*d-2)) volume 0 w := intervalIntegral.intervalIntegrable_rpow' exp
  constructor
  · exact intervalIntegral.integral_nonneg h (fun z hz=>alt_square_nonnegative U (by linarith) q hz.1 (hz.2.trans hH))
  · have P:=intervalIntegral.integral_mono_on h A (I.const_mul C) (fun z hz=>by
        change z^(2*d-2)*bracket U d H q z≤C*z^(2*d-2)
        rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (B z ⟨hz.1,hz.2.trans hH⟩) (rpow_nonneg hz.1 _))
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl exp),
      show 2*d-2+1=2*d-1 by ring,zero_rpow (by linarith),sub_zero] at P
    convert P using 1 <;> ring

theorem cutoff_error (U : CauchyData) {d H C ε : ℝ} (D : 1/2<d) (q : Plane)
    (H0 : 0≤H) (ep : 0≤ε) (Cp : 0≤C) (B : ∀z∈Icc 0 H,bracket U d H q z≤C) :
    0≤squareRay U d H 0 q-squareRay U d H ε q ∧
      squareRay U d H 0 q-squareRay U d H ε q≤C*ε^(2*d-1)/(2*d-1) := by
  let w:=bottom ε H
  have pos : 0≤w := le_min (le_max_right _ _) H0
  have cap : w≤H := min_le_right _ _
  have cut : w≤ε := (min_le_left _ _).trans (max_le le_rfl ep)
  have glue:=intervalIntegral.integral_add_adjacent_intervals (alt_integrable U D H q 0 w) (alt_integrable U D H q w H)
  have eq : squareRay U d H 0 q-squareRay U d H ε q=∫z in (0:ℝ)..w,squareDensity U d H q z := by
    unfold squareRay; rw [zero_bottom H0]; linarith only [glue]
  rw [eq]
  have J:=layer_integral U D q pos cap B
  refine ⟨J.1,J.2.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_rpow pos cut (by linarith only [D])) Cp) (by linarith)

theorem uniform_ray_limit (U : CauchyData) {d R : ℝ} (D : 1/2<d) (rp : 0≤R) (a b : ℝ) :
    TendstoUniformlyOn (fun ε q=>squareRay U d (capHeight a b R q) ε q)
      (fun q=>squareRay U d (capHeight a b R q) 0 q) (𝓝[>] 0) (span a b R) := by
  obtain ⟨C,cp,B⟩:=bracket_bound U d a b rp
  have J : 0<2*d-1 := by linarith
  have ur : Continuous (fun ε:ℝ=>C*ε^(2*d-1)/(2*d-1)) := ((continuous_rpow_const J.le).const_mul C).div_const _
  have lim : Tendsto (fun ε:ℝ=>C*ε^(2*d-1)/(2*d-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_rpow J.ne'] using ur.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ))
  rw [Metric.tendstoUniformlyOn_iff]; intro e E
  filter_upwards [lim.eventually_lt_const E,self_mem_nhdsWithin] with ε t ep
  intro q hq; have H:=cutoff_error U D q (height_nonnegative a b R q) (show 0<ε from ep).le cp (B q hq)
  rw [Real.dist_eq,abs_of_nonneg H.1]; exact H.2.trans_lt t

theorem cutoff_ray_cont (U : CauchyData) (d a b R : ℝ) {ε : ℝ} (ep : 0<ε) :
    Continuous (fun q=>squareRay U d (capHeight a b R q) ε q) := by
  let H:=capHeight a b R
  let w:=fun q=>bottom ε (H q)
  let f:=fun (q:Plane) (z:ℝ)=>(max z ε)^(2*d-2)*bracket U d (H q) q z
  have hc : Continuous H := height_cont a b R
  have wc : Continuous w := continuous_const.min hc
  have powC : Continuous (fun p:Point=>(max p.2 ε)^(2*d-2)) :=
    (continuous_snd.max continuous_const).rpow_const (fun p=>Or.inl (ep.trans_le (le_max_right p.2 ε)).ne')
  have F : Continuous f.uncurry := powC.mul (bracket_cont U d (hc.comp continuous_fst) continuous_fst continuous_snd)
  have A:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) F hc
  have B:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) F wc
  apply (A.sub B).congr; intro q
  have zc : Continuous (f q) := F.uncurry_left q
  change (∫z in (0:ℝ)..H q,f q z)-(∫z in (0:ℝ)..w q,f q z)=squareRay U d (H q) ε q
  rw [intervalIntegral.integral_interval_sub_left (zc.intervalIntegrable 0 (H q)) (zc.intervalIntegrable 0 (w q))]
  change (∫z in w q..H q,f q z)=∫z in w q..H q,squareDensity U d (H q) q z
  by_cases short : H q≤ε
  · have wh : w q=H q := by simp [w,bottom,max_eq_left ep.le,min_eq_right short]
    rw [wh]; simp
  · have wh : w q=ε := by simp [w,bottom,max_eq_left ep.le,min_eq_left (le_of_not_ge short)]
    change (∫z in w q..H q,f q z)=∫z in w q..H q,squareDensity U d (H q) q z
    rw [wh]; apply intervalIntegral.integral_congr; intro z hz
    rw [uIcc_of_le (le_of_not_ge short)] at hz
    unfold f; rw [max_eq_left hz.1]; rfl

theorem uncut_ray_continuousOn (U : CauchyData) {d R : ℝ} (D : 1/2<d) (rp : 0≤R) (a b : ℝ) :
    ContinuousOn (fun q=>squareRay U d (capHeight a b R q) 0 q) (span a b R) := by
  apply (uniform_ray_limit U D rp a b).continuousOn
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ε e using (cutoff_ray_cont U d a b R e).continuousOn

#print axioms cutoff_error
#print axioms uniform_ray_limit
end AdS4CFT3.ScalarPacket
