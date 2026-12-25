import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicClosed
import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPotentialUV
/-!
# Actual homogeneous physical vector UV readouts, both Cartesian drives

The common scaled gauge fields L_x,L_y are divided by μ.
At k=0 the actual physical E_i=−sL_i/μ, while the true
raised density current is (fL_i'−sL_i−aB_i)/μ; retaining
the metric contact is necessary for arbitrary metric sources.
The two cubic normal metric coefficients are genuine
weighted quadrature limits. Hodge rotates the very same
actual closed-horizon fields before taking their UV limits.
-/
noncomputable section
set_option maxHeartbeats 500000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous ExtremalAxial DyonicBulk

theorem actual_homogeneous_scaled_UV {a μ:ℝ} (μ0:μ≠0) (μa:μ^2=a) {s:ℂ}
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ):
    ActualScaledLabUV μ (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy)
      (-s*Lx 0/(μ:ℂ)) (-s*Ly 0/(μ:ℂ)) (canonical s Lx Dx/(μ:ℂ)-(μ:ℂ)*Bx)
      (canonical s Ly Dy/(μ:ℂ)-(μ:ℂ)*By):=by
  let C:=homogeneousOpticalPair a s Bx By Lx Dx Ly Dy
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have m2:(μ:ℂ)^2=(a:ℂ):=by exact_mod_cast μa
  have H:(a:ℂ)/(μ:ℂ)=(μ:ℂ):=((eq_div_iff m0).mpr (by simpa [pow_two] using m2)).symm
  have Gx: (Dx 0-s*Lx 0-(a:ℂ)*Bx)/(μ:ℂ)=canonical s Lx Dx/(μ:ℂ)-(μ:ℂ)*Bx:=by
    calc
      _=canonical s Lx Dx/(μ:ℂ)-((a:ℂ)/(μ:ℂ))*Bx:=by unfold canonical;ring
      _= _:=by rw [H]
  have Gy: (Dy 0-s*Ly 0-(a:ℂ)*By)/(μ:ℂ)=canonical s Ly Dy/(μ:ℂ)-(μ:ℂ)*By:=by
    calc
      _=canonical s Ly Dy/(μ:ℂ)-((a:ℂ)/(μ:ℂ))*By:=by unfold canonical;ring
      _= _:=by rw [H]
  refine ⟨?_,?_,?_,?_⟩
  · apply (((end_left X.fieldC).const_mul (-s)).div_const (μ:ℂ)).congr'
    filter_upwards [] with u
    simp [scaledBulkEx,Ex,homogeneousOpticalPair,homogeneousXYPair,homogeneousV]
  · apply (((end_left Y.fieldC).const_mul (-s)).div_const (μ:ℂ)).congr'
    filter_upwards [] with u
    simp [scaledBulkEy,Ey,homogeneousOpticalPair,homogeneousXYPair,homogeneousV]
  · have P:=(vector_current_uv X Bx).div_const (μ:ℂ)
    rw [Gx] at P
    apply P.congr'
    filter_upwards [] with u
    rw [vector_density_eq]
    simp [efDensityMatrix,scaledBulkJx,homogeneousOpticalPair,homogeneousXYPair,Jx,homogeneousV,homogeneousVD] <;>ring
  · have P:=(vector_current_uv Y By).div_const (μ:ℂ)
    rw [Gy] at P
    apply P.congr'
    filter_upwards [] with u
    rw [vector_density_eq]
    simp [efDensityMatrix,scaledBulkJy,homogeneousOpticalPair,homogeneousXYPair,Jy,homogeneousV,homogeneousVD] <;>ring

theorem actual_homogeneous_metric_UV {a:ℝ} {s:ℂ} {Lx Dx Ly Dy:ℝ→ℂ}
    (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ):
    Tendsto (fun u:ℝ=>(vectorB Lx Bx u-Bx)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 (4/3*Lx 0))∧
    Tendsto (fun u:ℝ=>(vectorB Ly By u-By)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 (4/3*Ly 0)):=
  ⟨vector_metric_normal Bx X.fieldC,vector_metric_normal By Y.fieldC⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
