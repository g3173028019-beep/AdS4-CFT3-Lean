import AdS4CFT3.BulkScalarPacketDiskEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Alternative scalar quantization: the unitarity-window energy

The slow branch Φ=z^Δ u, 1/2<Δ<3/2, is not covered by the ordinary
normalizable-cutoff statement. Its raw energy generally diverges to
minus infinity. We retain the actual (divergent) Hardy flux at finite
cutoff and prove that the improved positive norm is integrable and has
a finite limit. The independent time derivative and the two transverse
derivatives are retained. We do not assert a source-free mixed
boundary condition or global positivity for arbitrary designer gravity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity

def bracket (U : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :=
  (H^2-z^2)*(horizontalTerms U (q,z)+(U.direction eZ (q,z))^2)+2*d*(U.amp (q,z))^2

theorem bracket_cont {X : Type*} [TopologicalSpace X] (U : CauchyData) (d : ℝ)
    {h z : X→ℝ} {q : X→Plane} (H : Continuous h) (Q : Continuous q) (Z : Continuous z) :
    Continuous (fun p=>bracket U d (h p) (q p) (z p)) := by
  have P:=Q.prodMk Z; have V:=U.velC.comp P
  have xx:=(direction_cont U eX).comp P; have yy:=(direction_cont U eY).comp P
  have zz:=(direction_cont U eZ).comp P; have A:=U.ampC.continuous.comp P
  unfold bracket horizontalTerms; fun_prop

theorem alt_integrable (U : CauchyData) {d : ℝ} (D : 1/2<d) (H : ℝ) (q : Plane) (a b : ℝ) :
    IntervalIntegrable (squareDensity U d H q) volume a b := by
  have B : Continuous (bracket U d H q) := bracket_cont U d continuous_const continuous_const continuous_id
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith only [D] : -1<2*d-2)).mul_continuousOn B.continuousOn

theorem positive_ray_bracket (U : CauchyData) {d H z : ℝ} (D : 0≤d) (q : Plane) (hz : 0≤z) (cap : z≤H) :
    0≤bracket U d H q z := by
  have A : 0≤H^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz cap 2)
  unfold bracket horizontalTerms; positivity

theorem alt_square_nonnegative (U : CauchyData) {d H z : ℝ} (D : 0≤d) (q : Plane) (hz : 0≤z) (cap : z≤H) :
    0≤squareDensity U d H q z :=
  mul_nonneg (rpow_nonneg hz _) (positive_ray_bracket U D q hz cap)

theorem alt_raw_cont (U : CauchyData) {d H : ℝ} (q : Plane) {z : ℝ} (Z : 0<z) :
    ContinuousAt (rawDensity U d H q) z := by
  have P : ContinuousAt (fun t:ℝ=>t^d) z := continuousAt_id.rpow_const (Or.inl Z.ne')
  have pt : Continuous (fun t:ℝ=>(q,t)) := continuous_const.prodMk continuous_id
  have A:=(U.ampC.continuous.comp pt).continuousAt (x:=z)
  have Zc:=((direction_cont U eZ).comp pt).continuousAt (x:=z)
  have hr : Continuous (fun s:ℝ=>horizontalTerms U (q,s)) :=
    (((U.velC.comp pt).pow 2).add (((direction_cont U eX).comp pt).pow 2)).add (((direction_cont U eY).comp pt).pow 2)
  have F : ContinuousAt (field U d q) z := P.mul A
  have S : ContinuousAt (depthSlope U d q) z :=
    P.mul (((A.const_mul d).div continuousAt_id Z.ne').add Zc)
  have h2 : ContinuousAt (fun t:ℝ=>(H^2-t^2)/t^2) z :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_id.pow 2) (pow_ne_zero 2 Z.ne')
  exact (h2.mul ((S.pow 2).add (((F.pow 2).const_mul (d*(d-3))).div (continuousAt_id.pow 2)
    (pow_ne_zero 2 Z.ne')))).add ((h2.mul (P.pow 2)).mul hr.continuousAt)

theorem square_at_positive (U : CauchyData) (d H : ℝ) (q : Plane) {z : ℝ} (Z : 0<z) :
    ContinuousAt (squareDensity U d H q) z :=
  (continuousAt_id.rpow_const (Or.inl Z.ne')).mul
    ((bracket_cont U d continuous_const continuous_const continuous_id).continuousAt)

theorem alternative_cut (U : CauchyData) {d H ε : ℝ} (D : 1/2<d) (H0 : 0≤H) (ep : 0<ε) (q : Plane) :
    rawRay U d H ε q+faceFlux U d H q (bottom ε H)=squareRay U d H ε q := by
  by_cases N : H=0
  · simp [N,rawRay,squareRay,faceFlux,bottom,ep.le]
  let w:=bottom ε H
  have hp : 0<H := lt_of_le_of_ne H0 (Ne.symm N)
  have wp : 0<w := lt_min (lt_of_lt_of_le ep (le_max_left _ _)) hp
  have wh : w≤H := min_le_right _ _
  have M : IntervalIntegrable (rawDensity U d H q) volume w H :=
    ContinuousOn.intervalIntegrable_of_Icc wh (fun z hz=>(alt_raw_cont U q (wp.trans_le hz.1)).continuousWithinAt)
  have S:=alt_integrable U D H q w H
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=H) (fun z hz=>by
    rw [uIcc_of_le wh] at hz; exact compact_flux_deriv U d H q (wp.trans_le hz.1)) (M.sub S)
  have F : hardyFlux d H (field U d q) w=faceFlux U d H q w := normalizable_hardy_flux d H _ wp
  rw [intervalIntegral.integral_sub M S,cap_flux_zero,F,zero_sub] at K
  unfold rawRay squareRay; linarith only [K]

theorem alternative_ray_limit (U : CauchyData) {d H : ℝ} (D : 1/2<d) (hp : 0≤H) (q : Plane) :
    Tendsto (fun ε=>rawRay U d H ε q+faceFlux U d H q (bottom ε H)) (𝓝[>] 0)
      (𝓝 (squareRay U d H 0 q)) := by
  have C:=intervalIntegral.continuous_primitive (fun a b=>alt_integrable U D H q a b) H
  have W : Continuous (fun ε=>bottom ε H) := (continuous_id.max continuous_const).min continuous_const
  have T:=C.neg.comp W |>.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  change Tendsto (fun ε=> -(∫z in H..bottom ε H,squareDensity U d H q z)) (𝓝[>] 0)
    (𝓝 (-(∫z in H..bottom 0 H,squareDensity U d H q z))) at T
  simp_rw [←intervalIntegral.integral_symm] at T
  apply T.congr'; filter_upwards [self_mem_nhdsWithin] with ε e
  exact (alternative_cut U D hp e q).symm

theorem raw_diverges_for_slow_source (U : CauchyData) {d H : ℝ} (D : 1/2<d) (slow : d<3/2)
    (hp : 0<H) (q : Plane) (source : U.amp (q,0)≠0) :
    Tendsto (fun ε=>rawRay U d H ε q) (𝓝[>] 0) atBot := by
  have B : Continuous (fun ε:ℝ=>d*(H^2-ε^2)*(U.amp (q,ε))^2) := by
    have c : Continuous (fun ε:ℝ=>U.amp (q,ε)) := U.ampC.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_const.sub (continuous_id.pow 2)).const_mul d).mul (c.pow 2)
  have A : Tendsto (fun ε:ℝ=>d*(H^2-ε^2)*(U.amp (q,ε))^2) (𝓝[>] 0) (𝓝 (d*H^2*(U.amp (q,0))^2)) := by
    simpa only [zero_pow two_ne_zero,sub_zero] using B.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ))
  have dp : 0<d := by linarith only [D]
  have pos : 0<d*H^2*(U.amp (q,0))^2 := mul_pos (mul_pos dp (sq_pos_of_pos hp)) (sq_pos_of_ne_zero source)
  have Z:=A.pos_mul_atTop pos (tendsto_rpow_neg_nhdsGT_zero (by linarith only [slow] : 2*d-3<0))
  have F : Tendsto (fun ε=>faceFlux U d H q (bottom ε H)) (𝓝[>] 0) atTop := by
    apply Z.congr'; filter_upwards [Ioo_mem_nhdsGT hp] with ε e
    simp [faceFlux,bottom,max_eq_left e.1.le,min_eq_left e.2.le]; ring
  let E:=squareRay U d H 0 q
  have V:=(alternative_ray_limit U D hp.le q).eventually_lt_const (lt_add_one E)
  refine tendsto_atBot.mpr fun t=>?_
  filter_upwards [V,F.eventually_ge_atTop (E+1-t)] with ε upper large
  linarith only [upper,large]

/-- Both dimensions lie in the same stable bulk mass window, without
collapsing the alternate and standard boundary conditions. -/
theorem two_dimensions_one_mass {d : ℝ} (D : 1/2<d) (slow : d<3/2) :
    (3-d)*(3-d-3)=d*(d-3) ∧ -(9/4:ℝ)<d*(d-3) ∧ d*(d-3)< -(5/4:ℝ) := by
  refine ⟨by ring,?_,?_⟩
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr slow.ne)]
  · nlinarith only [mul_pos (sub_pos.mpr D) (by linarith only [slow] : 0<5/2-d)]

#print axioms alternative_cut
#print axioms raw_diverges_for_slow_source
end AdS4CFT3.ScalarPacket
