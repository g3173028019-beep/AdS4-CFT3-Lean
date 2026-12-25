import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFEndpoint
import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubicCore
/-!
# True static exterior transverse cubic metric coefficient

The genuine static decaying axial field has true UV
Dirichlet-to-Neumann momentum P₀. Its original
Schwarzschild metric solves a true first-order constraint,
so the integrated temporal metric coefficient equals
(−k P₀+n A₀)/3. The constant spatial shear source has no
normalizable cubic mode at s=0. No ordinary horizon
derivative hypothesis is added.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def staticAxialTimeRate (k n:ℝ) (Y A:ℝ→ℂ) (u:ℝ):ℂ:=
  -(k:ℂ)*Y u+(n:ℂ)*(u:ℂ)*A u

theorem ext_static_axial_actual_UV_normal {k n:ℝ} (hk:k≠0) (ch:n^2=12)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair (k^2) (k*n) Y P A Q):
    HasDerivWithinAt A (Q 0) (Ici 0) 0∧
      Tendsto (fun u:ℝ=>(staticAxialTime k Y P u-staticAxialTime k Y P 0+
        (k:ℂ)*Y 0*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ))
        (𝓝 ((-(k:ℂ)*P 0+(n:ℂ)*A 0)/3)):=by
  obtain ⟨YD,AD⟩:=static_axial_actual_UV_slopes B
  have T:ContinuousOn (staticAxialTime k Y P) (Ico 0 1):=static_axial_time_cont B.yC B.pC
  have M:=static_axial_original_equations hk ch B 0
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt (staticAxialTime k Y P) ((u:ℂ)*staticAxialTimeRate k n Y A u) u:=by
    intro u U
    apply (M.timeD u U).congr_deriv
    unfold timeSlope staticAxialTimeRate;push_cast;ring
  have x:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 0:=(hasDerivAt_id' (0:ℝ)).ofReal_comp
  have R:HasDerivWithinAt (staticAxialTimeRate k n Y A) (3*((-(k:ℂ)*P 0+(n:ℂ)*A 0)/3)) (Ici 0) 0:=by
    apply ((YD.const_mul (-(k:ℂ))).fun_add ((x.hasDerivWithinAt.const_mul (n:ℂ)).fun_mul AD)).congr_deriv
    norm_num
    ring
  have R0:staticAxialTimeRate k n Y A 0=2*(-(k:ℂ)*Y 0/2):=by simp [staticAxialTimeRate];ring
  have E:=complex_cubic_from_rate T D R0 R
  refine ⟨AD,?_⟩
  apply E.congr'
  filter_upwards [] with u
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
