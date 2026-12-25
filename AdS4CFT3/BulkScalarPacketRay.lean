import AdS4CFT3.BulkScalarPacketStress
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact cutoff and continuous UV completion for every cap ray

The cutoff is the common Cartesian depth ε, not a distinct parameter
for every transverse position: the lower endpoint is clipped to H when
the ray lies entirely above the regulated integration domain.  Moving
and collapsed rays are included. The improved integrand is continuous
for Δ≥3/2, and the regulated *bare* integral is represented by the
improved integral minus its genuine boundary flux.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity

def bottom (ε H : ℝ) := min (max ε 0) H
def faceFlux (U : CauchyData) (d H : ℝ) (q : Plane) (z : ℝ) :=
  d*(H^2-z^2)*z^(2*d-3)*(U.amp (q,z))^2
def rawRay (U : CauchyData) (d H ε : ℝ) (q : Plane) :=
  ∫z in bottom ε H..H,rawDensity U d H q z
def squareRay (U : CauchyData) (d H ε : ℝ) (q : Plane) :=
  ∫z in bottom ε H..H,squareDensity U d H q z
def completedRay (U : CauchyData) (d H ε : ℝ) (q : Plane) :=
  squareRay U d H ε q-faceFlux U d H q (bottom ε H)

theorem square_cont_comp {X : Type*} [TopologicalSpace X] (U : CauchyData) {d : ℝ} (D : 1≤d)
    {h z : X→ℝ} {q : X→Plane} (H : Continuous h) (Q : Continuous q) (Z : Continuous z) :
    Continuous (fun p=>squareDensity U d (h p) (q p) (z p)) := by
  have point:=Q.prodMk Z
  have W:=U.velC.comp point
  have Xc:=(direction_cont U eX).comp point
  have Yc:=(direction_cont U eY).comp point
  have Zc:=(direction_cont U eZ).comp point
  have A:=U.ampC.continuous.comp point
  have P:=(Real.continuous_rpow_const (by linarith only [D] : 0≤2*d-2)).comp Z
  exact P.mul (((H.pow 2).sub (Z.pow 2)).mul ((((W.pow 2).add (Xc.pow 2)).add (Yc.pow 2)).add (Zc.pow 2)) |>.add
    ((A.pow 2).const_mul (2*d)))

theorem face_cont_comp {X : Type*} [TopologicalSpace X] (U : CauchyData) {d : ℝ} (D : 3/2≤d)
    {h z : X→ℝ} {q : X→Plane} (H : Continuous h) (Q : Continuous q) (Z : Continuous z) :
    Continuous (fun p=>faceFlux U d (h p) (q p) (z p)) := by
  have P:=(Real.continuous_rpow_const (by linarith only [D] : 0≤2*d-3)).comp Z
  exact ((((H.pow 2).sub (Z.pow 2)).const_mul d).mul P).mul ((U.ampC.continuous.comp (Q.prodMk Z)).pow 2)

theorem raw_cont_at (U : CauchyData) {d H : ℝ} (D : 3/2≤d) (q : Plane) {z : ℝ} (Z : 0<z) :
    ContinuousAt (rawDensity U d H q) z := by
  have P : Continuous (fun s:ℝ=>s^d) := Real.continuous_rpow_const (by linarith only [D])
  have Q : Continuous (fun s:ℝ=>(q,s)) := continuous_const.prodMk continuous_id
  have A:=U.ampC.continuous.comp Q
  have Zc:=(direction_cont U eZ).comp Q
  have hr : Continuous (fun s:ℝ=>horizontalTerms U (q,s)) :=
    (((U.velC.comp Q).pow 2).add (((direction_cont U eX).comp Q).pow 2)).add (((direction_cont U eY).comp Q).pow 2)
  have F : Continuous (field U d q) := P.mul A
  have S : ContinuousAt (depthSlope U d q) z :=
    P.continuousAt.mul (((A.continuousAt.const_mul d).div continuousAt_id Z.ne').add Zc.continuousAt)
  have h2 : ContinuousAt (fun t:ℝ=>(H^2-t^2)/t^2) z :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_id.pow 2) (pow_ne_zero 2 Z.ne')
  exact (h2.mul ((S.pow 2).add (((F.continuousAt.pow 2).const_mul (d*(d-3))).div (continuousAt_id.pow 2)
    (pow_ne_zero 2 Z.ne')))).add ((h2.mul (P.continuousAt.pow 2)).mul hr.continuousAt)

theorem finite_ray_identity (U : CauchyData) {d H ε : ℝ} (D : 3/2≤d) (Hp : 0≤H) (ep : 0<ε) (q : Plane) :
    rawRay U d H ε q=completedRay U d H ε q := by
  by_cases zero : H=0
  · simp [zero,rawRay,completedRay,squareRay,faceFlux,bottom,ep.le]
  have H0 : 0<H := lt_of_le_of_ne Hp (Ne.symm zero)
  let w:=bottom ε H
  have w0 : 0<w := lt_min (lt_of_lt_of_le ep (le_max_left _ _)) H0
  have cap : w≤H := min_le_right _ _
  have R : IntervalIntegrable (rawDensity U d H q) volume w H :=
    ContinuousOn.intervalIntegrable_of_Icc cap (fun z hz=>(raw_cont_at U D q (w0.trans_le hz.1)).continuousWithinAt)
  have S : Continuous (squareDensity U d H q) :=
    square_cont_comp U (by linarith only [D]) continuous_const continuous_const continuous_id
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=w) (b:=H) (fun z hz=>by
    rw [uIcc_of_le cap] at hz
    exact compact_flux_deriv U d H q (w0.trans_le hz.1)) (R.sub (S.intervalIntegrable ..))
  rw [intervalIntegral.integral_sub R (S.intervalIntegrable ..),cap_flux_zero,zero_sub] at T
  have F : hardyFlux d H (field U d q) w=faceFlux U d H q w :=
    normalizable_hardy_flux d H (fun s=>U.amp (q,s)) w0
  change (∫z in w..H,rawDensity U d H q z)=(∫z in w..H,squareDensity U d H q z)-faceFlux U d H q w
  rw [←F]; linarith only [T]

theorem ray_square_joint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (U : CauchyData) {d : ℝ} (D : 1≤d)
    {h ε : X→ℝ} {q : X→Plane} (H : Continuous h) (E : Continuous ε) (Q : Continuous q) :
    Continuous (fun p=>squareRay U d (h p) (ε p) (q p)) := by
  let f:=fun (p:X) (z:ℝ)=>squareDensity U d (h p) (q p) z
  have F : Continuous f.uncurry := square_cont_comp U D (H.comp continuous_fst) (Q.comp continuous_fst) continuous_snd
  have h1:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) F H
  have B : Continuous (fun p=>bottom (ε p) (h p)) := (E.max continuous_const).min H
  have h2:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ:=volume) (a₀:=0) F B
  apply (h1.sub h2).congr; intro p
  have c : Continuous (f p) := F.uncurry_left p
  exact intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..) (c.intervalIntegrable ..)

theorem ray_complete_joint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (U : CauchyData) {d : ℝ} (D : 3/2≤d)
    {h ε : X→ℝ} {q : X→Plane} (H : Continuous h) (E : Continuous ε) (Q : Continuous q) :
    Continuous (fun p=>completedRay U d (h p) (ε p) (q p)) :=
  (ray_square_joint U (by linarith only [D]) H E Q).sub (face_cont_comp U D H Q ((E.max continuous_const).min H))

#print axioms finite_ray_identity
#print axioms ray_complete_joint
end AdS4CFT3.ScalarPacket
