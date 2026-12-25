import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicLabGraph
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicDC
/-!
# Identification of the actual hot homogeneous magnetic bulk
optical coefficient with the analytic master conductivity

Every true Dirichlet source has the unique canonical response
given by the same actual analytic Green curve. Thus any
nontrivial genuine rotated source-to-bulk profile's optical
coefficient is necessarily the analytic conductivity used in
the proved finite-angle DC limit. The identification uses
actual equality of the radial fields and derivative uniqueness,
not a separately postulated continuation of the response.
-/
noncomputable section
set_option maxHeartbeats 300000
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

theorem actual_hot_optical_canonical_calibration {a:ℝ} (ha:0≤a) (hot:a<3)
    {s:ℂ} (S:s∈closedRight) {Y DY:ℝ→ℂ} (U:RegularEF a 0 0 s Y DY):
    canonical s Y DY=Y 0*opticalGreen a ha hot s:=by
  obtain ⟨X,DX,R,X0,G⟩:=actual_optical_green_source ha hot S
  let r:=Y 0
  let L:=fun u=>r*X u
  let D:=fun u=>r*DX u
  have A:RegularEF a 0 0 s L D:=R.scale r
  have H:L 0=Y 0:=by unfold L r;rw [X0,mul_one]
  obtain ⟨Z,DZ,B,Z0,E⟩:=actual_homogeneous_optical ha hot S (Y 0)
  have Eq:EqOn Y L (Icc 0 1):=fun u U'=> (E Y DY U rfl U').trans (E L D A H U').symm
  have DQ:=slope_eqOn U A Eq
  have P:canonical s Y DY=canonical s L D:=by
    unfold canonical
    rw [Eq (show (0:ℝ)∈Icc 0 1 by norm_num),DQ (show (0:ℝ)∈Icc 0 1 by norm_num)]
  rw [P,←G]
  unfold L D canonical r
  ring

theorem actual_hot_homogeneous_profile_sigma {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} {σ Bx By x y ex ey jx jy:ℂ}
    (P:ActualHomogeneousLabOptical a μ s c b σ Bx By x y ex ey jx jy)
    (src:x≠0∨y≠0):σ=opticalSigma a ha.le hot s:=by
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,Lx0,Ly0,Gx,Gy,_,_,_,_⟩:=P.fields
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0.ne'
  rcases src with n|n
  · have E:=actual_hot_optical_canonical_calibration ha.le hot S X
    rw [Lx0,Gx] at E
    have G:(μ:ℂ)*x*σ=(μ:ℂ)*x*opticalSigma a ha.le hot s:=by
      unfold opticalSigma
      linear_combination (norm:=ring) E
    exact (mul_left_cancel₀ (mul_ne_zero m0 n) G)
  · have E:=actual_hot_optical_canonical_calibration ha.le hot S Y
    rw [Ly0,Gy] at E
    have G:(μ:ℂ)*y*σ=(μ:ℂ)*y*opticalSigma a ha.le hot s:=by
      unfold opticalSigma
      linear_combination (norm:=ring) E
    exact (mul_left_cancel₀ (mul_ne_zero m0 n) G)

theorem genuine_hot_homogeneous_lab_sigma {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (μa:μ^2=a)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (Bx By ex ey:ℂ):
    let σ:=opticalSigma a ha.le hot s
    let V:=-(μ:ℂ)
    let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
    let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
    let D:=labDen σ σ c b
    ActualHomogeneousLabOptical a μ s c b σ Bx By x y ex ey
      (σ/D*ex+labHall σ σ c b*ey+(c:ℂ)*V/D*Bx-(b:ℂ)*σ*V/D*By)
      (σ/D*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/D*Bx+(c:ℂ)*V/D*By):=by
  obtain ⟨σ,_,P⟩:=actual_homogeneous_lab_optical ha hot.le μ0 μa S s0
  have H:dualMetricOrigX σ σ (-(μ:ℂ)) (-(μ:ℂ)) 1 0 0 0 1 0=1:=by
    unfold dualMetricOrigX metricOrigX labDen
    norm_num
  have Q:σ=opticalSigma a ha.le hot s:=by
    obtain ⟨_,A,_⟩:=P 1 0 (by norm_num) 0 0 1 0
    apply actual_hot_homogeneous_profile_sigma ha hot μ0 S s0 A
    exact Or.inl (by rw [H];norm_num)
  rw [Q] at P
  exact (P c b angle Bx By ex ey).2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
