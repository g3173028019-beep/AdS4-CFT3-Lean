import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdGreen
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicLabGraph
/-!
# Exact identification with the genuine extremal dyonic homogeneous bulk graph

The threshold analytic coefficient determines the canonical
response of every true homogeneous extremal optical field
by actual strong Dirichlet uniqueness and slope uniqueness.
The physical arbitrary metric/electric dyonic bulk graph
therefore uses exactly this threshold coefficient, not a
different analytic continuation or a Euclidean-only response.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open HomogeneousOptical ExtremalLab

theorem actual_extremal_threshold_canonical_calibration {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    {Y DY:ℝ→ℂ} (U:RegularEF 3 0 0 s Y DY):
    canonical s Y DY=Y 0*thresholdOpticalGreen s:=by
  obtain ⟨X,DX,R,X0,G⟩:=actual_threshold_optical_green_source S s0
  let r:=Y 0
  let L:=fun u=>r*X u
  let D:=fun u=>r*DX u
  have A:RegularEF 3 0 0 s L D:=R.scale r
  have H:L 0=Y 0:=by unfold L r;rw [X0,mul_one]
  have E:EqOn Y L (Icc 0 1):=axial_arbitrary_regular_unique (by norm_num) homogeneous_optical_root S s0 U A H.symm
  have DQ:=slope_eqOn U A E
  have P:canonical s Y DY=canonical s L D:=by
    unfold canonical
    rw [E (show (0:ℝ)∈Icc 0 1 by norm_num),DQ (show (0:ℝ)∈Icc 0 1 by norm_num)]
  rw [P,←G]
  unfold L D canonical r
  ring

theorem actual_extremal_threshold_profile_sigma {μ:ℝ} (μ0:0<μ)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} {σ Bx By x y ex ey jx jy:ℂ}
    (P:ActualHomogeneousLabOptical 3 μ s c b σ Bx By x y ex ey jx jy) (src:x≠0∨y≠0):
    σ=thresholdOpticalSigma s:=by
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,Lx0,Ly0,Gx,Gy,_,_,_,_⟩:=P.fields
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0.ne'
  rcases src with n|n
  · have E:=actual_extremal_threshold_canonical_calibration S s0 X
    rw [Lx0,Gx] at E
    have G:(μ:ℂ)*x*σ=(μ:ℂ)*x*thresholdOpticalSigma s:=by
      unfold thresholdOpticalSigma
      linear_combination (norm:=ring) E
    exact mul_left_cancel₀ (mul_ne_zero m0 n) G
  · have E:=actual_extremal_threshold_canonical_calibration S s0 Y
    rw [Ly0,Gy] at E
    have G:(μ:ℂ)*y*σ=(μ:ℂ)*y*thresholdOpticalSigma s:=by
      unfold thresholdOpticalSigma
      linear_combination (norm:=ring) E
    exact mul_left_cancel₀ (mul_ne_zero m0 n) G

/-- The calibrated actual closed-horizon source-to-response
graph for all four independent physical sources. -/
theorem actual_extremal_threshold_lab_graph {μ:ℝ} (μ0:0<μ) (μa:μ^2=3)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (Bx By ex ey:ℂ):
    let σ:=thresholdOpticalSigma s
    let V:=-(μ:ℂ)
    let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
    let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
    let D:=labDen σ σ c b
    ActualHomogeneousLabOptical 3 μ s c b σ Bx By x y ex ey
      (σ/D*ex+labHall σ σ c b*ey+(c:ℂ)*V/D*Bx-(b:ℂ)*σ*V/D*By)
      (σ/D*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/D*Bx+(c:ℂ)*V/D*By):=by
  obtain ⟨σ,_,P⟩:=actual_homogeneous_lab_optical (by norm_num) le_rfl μ0 μa S s0
  have H:dualMetricOrigX σ σ (-(μ:ℂ)) (-(μ:ℂ)) 1 0 0 0 1 0=1:=by
    unfold dualMetricOrigX metricOrigX labDen
    norm_num
  have Q:σ=thresholdOpticalSigma s:=by
    obtain ⟨_,A,_⟩:=P 1 0 (by norm_num) 0 0 1 0
    apply actual_extremal_threshold_profile_sigma μ0 S s0 A
    exact Or.inl (by rw [H];norm_num)
  rw [Q] at P
  exact (P c b angle Bx By ex ey).2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
