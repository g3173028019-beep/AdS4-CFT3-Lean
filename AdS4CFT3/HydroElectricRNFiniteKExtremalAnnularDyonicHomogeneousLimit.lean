import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularLongitudinalMomentum
import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularDyonicGraph
/-!
# Actual all-angle electric-to-current graph in the zero-momentum limit

The physical longitudinal and transverse diagonals approach
the same genuine homogeneous extremal optical admittance.
For every real electric/magnetic Hodge angle the exact
source determinant stays nonzero at the limit by the
strict positive-real optical response. The physical
finite-momentum current pair with vanishing metric drives
therefore converges to the actual homogeneous magnetic
lab current pair. Frequency is held nonzero throughout.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial

def physicalMomentumFamily (μ:ℝ) (μ0:0<μ) (μ2:μ^2=3) (q:ℝ) (q0:q≠0):ExtremePhysicalFamily:=
  ⟨μ,q,μ0,μ2,q0⟩

theorem actual_annular_diagonal_homogeneous_limit {ι:Type*} {l:Filter ι}
    (μ:ℝ) (μ0:0<μ) (μ2:μ^2=3) {q:ι→ℝ} (q0:∀i,q i≠0) (Q:Tendsto q l (𝓝 0))
    {s:ℂ} (S:s∈closedPuncturedRight):
    let F:=fun i=>physicalMomentumFamily μ μ0 μ2 (q i) (q0 i)
    Tendsto (fun i=>annularL (F i) s) l (𝓝 (thresholdOpticalSigma s))∧
    Tendsto (fun i=>annularU (F i) s) l (𝓝 (thresholdOpticalSigma s)):=by
  let F:=fun i=>physicalMomentumFamily μ μ0 μ2 (q i) (q0 i)
  let K:=fun i=>(F i).K
  let m:=fun i=>((F i).μ*(F i).q)*(2*(F i).μ)
  have KL:Tendsto K l (𝓝 0):=by
    have T:=(Q.const_mul μ).pow 2
    simpa [K,F,physicalMomentumFamily,ExtremePhysicalFamily.K,Pi.pow_def] using T
  have ML:Tendsto m l (𝓝 0):=by
    simpa [m,F,physicalMomentumFamily] using (Q.const_mul μ).mul_const (2*μ)
  refine ⟨?_,?_⟩
  · exact actual_extremal_longitudinal_optical_limit (fun i=>(F i).Kpos) KL μ μ0.ne' S
  · have T:=(actual_extremal_transverse_matrix_homogeneous_limit KL ML S).2.2
    exact T.div_const (-s)

theorem actual_annular_dyonic_current_homogeneous_limit {ι:Type*} {l:Filter ι}
    (μ:ℝ) (μ0:0<μ) (μ2:μ^2=3) {q:ι→ℝ} (q0:∀i,q i≠0) (Q:Tendsto q l (𝓝 0))
    {s:ℂ} (S:s∈closedPuncturedRight) {c b:ℝ} (angle:c^2+b^2=1) (ex ey:ℂ):
    let F:=fun i=>physicalMomentumFamily μ μ0 μ2 (q i) (q0 i)
    let σ:=thresholdOpticalSigma s
    Tendsto (fun i=>annularJX (F i) c b 0 0 ex ey s) l
      (𝓝 (σ/labDen σ σ c b*ex+labHall σ σ c b*ey))∧
    Tendsto (fun i=>annularJY (F i) c b 0 0 ex ey s) l
      (𝓝 (σ/labDen σ σ c b*ey-labHall σ σ c b*ex)):=by
  let F:=fun i=>physicalMomentumFamily μ μ0 μ2 (q i) (q0 i)
  let σ:=thresholdOpticalSigma s
  obtain ⟨L,U⟩:=actual_annular_diagonal_homogeneous_limit μ μ0 μ2 q0 Q S
  have pr:0<σ.re:=actual_threshold_optical_sigma_positive S.1 (by simpa using S.2)
  have n:labDen σ σ c b≠0:=ext_lab_den_nonzero pr pr angle
  have D:Tendsto (fun i=>annularDen (F i) c b s) l (𝓝 (labDen σ σ c b)):=by
    exact (tendsto_const_nhds (x:=(c:ℂ)^2)).add ((L.const_mul ((b:ℂ)^2)).mul U)
  have H:Tendsto (fun i=>labHall (annularL (F i) s) (annularU (F i) s) c b) l (𝓝 (labHall σ σ c b)):=by
    have A:Tendsto (fun i=>1-annularL (F i) s*annularU (F i) s) l (𝓝 (1-σ*σ)):=tendsto_const_nhds.sub (L.mul U)
    exact (A.const_mul ((c:ℂ)*(b:ℂ))).div D n
  have X:=((L.div D n).mul_const ex).add (H.mul_const ey)
  have Y:=((U.div D n).mul_const ey).sub (H.mul_const ex)
  exact ⟨by simpa [annularJX,Pi.div_def] using X,by simpa [annularJY,Pi.div_def] using Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
