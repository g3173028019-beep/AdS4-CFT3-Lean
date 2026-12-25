import AdS4CFT3.BulkScalarLogBFAnomaly
import AdS4CFT3.BulkBallScalarHardyCut

/-!
# The universal BF logarithmic subtraction survives smooth radial deformations

Here Φ=z√z[A log(z/ell)+B+z w(z)]. The function w is arbitrary C¹;
only the leading indicial pair is held fixed. Start with the actual bare
Klein–Gordon energy density and its finite-cutoff flux. After removing
the universal logarithm, everything depending on w is an ordinary,
continuous radial integral. No positivity of this scheme-dependent
finite part is asserted when sources are turned on.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.ScalarLogBF
open BulkBallGravity

def regularSlope (w : ℝ→ℝ) (z : ℝ) := w z+z*deriv w z
def amplitude (A B ell : ℝ) (w : ℝ→ℝ) (z : ℝ) := profile A B ell z+z*w z
def phi (A B ell : ℝ) (w : ℝ→ℝ) (z : ℝ) := z*sqrt z*amplitude A B ell w z
def slopePhi (A B ell : ℝ) (w : ℝ→ℝ) (z : ℝ) :=
  sqrt z*((3/2)*amplitude A B ell w z+A+z*regularSlope w z)
def smoothDensity (A B ell H : ℝ) (w : ℝ→ℝ) (z : ℝ) :=
  (H^2-z^2)*(2*A*regularSlope w z+z*(regularSlope w z)^2)+
    3*(2*z*weightedProfile A B ell z*w z+z^3*(w z)^2)
def raw (A B ell H : ℝ) (w : ℝ→ℝ) (z : ℝ) :=
  massEnergy (3/2) H z (phi A B ell w z) (slopePhi A B ell w z)
def flux (A B ell H : ℝ) (w : ℝ→ℝ) (z : ℝ) :=
  (3/2)*(H^2-z^2)*(amplitude A B ell w z)^2
def energyAtCut (A B ell H : ℝ) (w : ℝ→ℝ) (ε : ℝ) :=
  (∫z in ε..H,raw A B ell H w z)+flux A B ell H w ε-subtraction A ell H ε
def finiteEnergy (A B ell H : ℝ) (w : ℝ→ℝ) :=
  finitePart A B ell H+∫z in (0:ℝ)..H,smoothDensity A B ell H w z

theorem regular_cont {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) : Continuous (regularSlope w) :=
  W.continuous.add (continuous_id.mul (W.continuous_deriv (by norm_num)))

theorem smooth_density_cont (A B ell H : ℝ) {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) :
    Continuous (smoothDensity A B ell H w) := by
  have c:=regular_cont W; have g:=weighted_continuous A B ell; have v:=W.continuous
  unfold smoothDensity; fun_prop

theorem amplitude_jet (A B ell : ℝ) {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) {z : ℝ} (zp : 0<z) :
    HasDerivAt (amplitude A B ell w) (A/z+regularSlope w z) z := by
  have X:=(hasDerivAt_id' z).fun_mul ((W.differentiable one_ne_zero z).hasDerivAt)
  apply ((profile_jet A B ell zp).fun_add X).congr_deriv
  unfold regularSlope; ring

theorem actual_phi_jet (A B ell : ℝ) {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) {z : ℝ} (zp : 0<z) :
    HasDerivAt (phi A B ell w) (slopePhi A B ell w z) z := by
  have R:=(hasDerivAt_id' z).fun_mul (hasDerivAt_sqrt zp.ne')
  apply (R.fun_mul (amplitude_jet A B ell W zp)).congr_deriv
  unfold slopePhi; field_simp [zp.ne',(sqrt_pos.mpr zp).ne']; ring_nf; rw [sq_sqrt zp.le]; ring

theorem square_splits (A B ell H : ℝ) (w : ℝ→ℝ) {z : ℝ} (zp : 0<z) :
    positiveEnergy (3/2) H z (phi A B ell w z) (slopePhi A B ell w z)=
      completed A B ell H z+smoothDensity A B ell H w z := by
  unfold positiveEnergy phi slopePhi smoothDensity completed amplitude
  rw [←weighted_identity]; field_simp [zp.ne']; ring_nf; rw [sq_sqrt zp.le]; ring

theorem actual_flux (A B ell H : ℝ) (w : ℝ→ℝ) {z : ℝ} (zp : 0<z) :
    hardyFlux (3/2) H (phi A B ell w) z=flux A B ell H w z :=
  bf_flux_exact H (amplitude A B ell w) zp

theorem pointwise_cut_cont (A B ell H : ℝ) {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) {z : ℝ} (zp : 0<z) :
    ContinuousAt (raw A B ell H w) z ∧ ContinuousAt (completed A B ell H) z := by
  have u:=(amplitude_jet A B ell W zp).continuousAt
  have v:=(actual_phi_jet A B ell W zp).continuousAt
  have J:=(regular_cont W).continuousAt (x:=z)
  have T:=(profile_jet A B ell zp).continuousAt
  have S : ContinuousAt (slopePhi A B ell w) z := by unfold slopePhi; fun_prop
  unfold raw massEnergy completed; constructor <;> fun_prop (disch := positivity)

theorem finite_regulator (A B ell : ℝ) {H ε : ℝ} (ep : 0<ε) (cap : ε≤H)
    {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) :
    energyAtCut A B ell H w ε=finitePart A B ell H-localTail A B ell ε+
      ∫z in ε..H,smoothDensity A B ell H w z := by
  have R : ContinuousOn (raw A B ell H w) (Icc ε H) :=
    fun z hz=>(pointwise_cut_cont A B ell H W (ep.trans_le hz.1)).1.continuousWithinAt
  have C : ContinuousOn (completed A B ell H) (Icc ε H) :=
    fun z hz=>(pointwise_cut_cont A B ell H W (ep.trans_le hz.1)).2.continuousWithinAt
  have D:=smooth_density_cont A B ell H W
  let P:=fun z=>positiveEnergy (3/2) H z (phi A B ell w z) (slopePhi A B ell w z)
  have eq : EqOn P (fun z=>completed A B ell H z+smoothDensity A B ell H w z) (Icc ε H) :=
    fun z hz=>square_splits A B ell H w (ep.trans_le hz.1)
  have PI : IntervalIntegrable P volume ε H :=
    ((C.add D.continuousOn).congr (fun z hz=>eq hz)).intervalIntegrable_of_Icc cap
  have J:=(finite_radial_energy (Δ:=3/2) (by norm_num) ep cap
    (fun z hz=>actual_phi_jet A B ell W (ep.trans_le hz.1)) (R.intervalIntegrable_of_Icc cap) PI).1
  change (∫z in ε..H,raw A B ell H w z)+_=∫z in ε..H,P z at J
  rw [actual_flux A B ell H w ep] at J
  have Psum : (∫z in ε..H,P z)=(∫z in ε..H,completed A B ell H z)+(∫z in ε..H,smoothDensity A B ell H w z) := by
    rw [←intervalIntegral.integral_add (C.intervalIntegrable_of_Icc cap) (D.intervalIntegrable ..)]
    apply intervalIntegral.integral_congr; rwa [uIcc_of_le cap]
  unfold energyAtCut; rw [J,Psum]
  linarith only [at_cutoff A B ell ep cap]

theorem bare_with_counterterms_limit (A B ell : ℝ) {H : ℝ} (hp : 0<H)
    {w : ℝ→ℝ} (W : ContDiff ℝ 1 w) :
    Tendsto (energyAtCut A B ell H w) (𝓝[>] 0) (𝓝 (finiteEnergy A B ell H w)) := by
  let s:=smoothDensity A B ell H w
  have c : Continuous s := smooth_density_cont A B ell H W
  have T : Continuous (fun ε=>∫z in H..ε,s z) := intervalIntegral.continuous_primitive (fun _ _=>c.intervalIntegrable ..) H
  have V:=T.neg.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  change Tendsto (fun ε=> -(∫z in H..ε,s z)) (𝓝[>] 0) (𝓝 (-(∫z in H..0,s z))) at V
  simp_rw [←intervalIntegral.integral_symm] at V
  have K:=((tail_vanishes A B ell).const_sub (finitePart A B ell H)).add V
  rw [sub_zero] at K
  apply K.congr'; filter_upwards [Ioo_mem_nhdsGT hp] with ε e
  exact (finite_regulator A B ell e.1 e.2.le W).symm

theorem deformation_scale_invariance (A B H : ℝ) (w : ℝ→ℝ) {ell c : ℝ}
    (lp : 0<ell) (cp : 0<c) : smoothDensity A (B+A*log c) (c*ell) H w=smoothDensity A B ell H w := by
  funext z; unfold smoothDensity; rw [←weighted_identity,←weighted_identity,profile_rescale A B lp cp]

theorem general_ray_anomaly (A B H : ℝ) (w : ℝ→ℝ) {ell c : ℝ} (lp : 0<ell) (cp : 0<c) :
    finiteEnergy A (B+A*log c) (c*ell) H w=finiteEnergy A B ell H w-H^2*A^2*log c := by
  unfold finiteEnergy; rw [scale_anomaly A B H lp cp,deformation_scale_invariance A B H w lp cp]; ring

#print axioms bare_with_counterterms_limit
#print axioms general_ray_anomaly
end AdS4CFT3.ScalarLogBF
