import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFEndpoint
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledUV
/-!
# Physical static transverse potential and current

At exactly zero frequency the independent source is the
transverse vector potential, not Ey/(-s). The true decaying
static mixed solution in the same covariant EF gauge has
actual normalized potential A/2 and current Q/2−μ Y/(k)
at the AdS boundary. The genuine static canonical momentum,
rather than a presumed finite ordinary horizon derivative,
supplies the boundary current. The same metric contact is
present even at zero frequency.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def actualScaledStaticAy (μ k:ℝ) (Y P A:ℝ→ℂ) (u:ℝ):ℂ:=
  (axialPhysicalEF k (2*μ) 0 Y (staticAxialSlope P) A u).gaugeY/(μ:ℂ)

theorem actual_scaled_static_axial_UV {μ k:ℝ} (μ0:μ≠0) (μ2:μ^2=3) (hk:k≠0)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair (k^2) (k*(2*μ)) Y P A Q):
    Tendsto (actualScaledStaticAy μ k Y P A) (𝓝[>](0:ℝ)) (𝓝 (A 0/2))∧
    Tendsto (actualScaledAxialCurrent μ k 0 Y (staticAxialSlope P) A
      (staticAxialEFFirst k (2*μ) Y P A Q)) (𝓝[>](0:ℝ)) (𝓝 (Q 0/2-(μ:ℂ)/(k:ℂ)*Y 0)):=by
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have m2:(μ:ℂ)^2=3:=by exact_mod_cast μ2
  have fL:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have x:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun u:ℝ=>(u:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have y:=axial_static_uv_cont B.yC
  have p:=axial_static_uv_cont B.pC
  have a:=axial_static_uv_cont B.aC
  have q:=axial_static_uv_cont B.qC
  have V:Tendsto (axialEFVy k 0 Y (staticAxialSlope P)) (𝓝[>](0:ℝ)) (𝓝 (Y 0/(k:ℂ))):=by
    have T:=((fL.mul y).sub (x.mul p)).div_const (k:ℂ)
    simp only [one_mul,zero_mul,sub_zero] at T
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
    unfold axialEFVy staticAxialSlope
    field_simp [k0,f0] <;>ring
  constructor
  · apply (a.div_const 2).congr'
    filter_upwards [] with u
    unfold actualScaledStaticAy axialPhysicalEF
    push_cast
    field_simp [m0] <;>ring
  · have T:=((q.const_mul ((μ:ℂ)/2)).sub (V.const_mul (3:ℂ))).div_const (μ:ℂ)
    have E0:(3:ℂ)/(μ:ℂ)=(μ:ℂ):=((eq_div_iff m0).mpr (by simpa [pow_two] using m2)).symm
    have E:((μ:ℂ)/2*Q 0-3*(Y 0/(k:ℂ)))/(μ:ℂ)=Q 0/2-(μ:ℂ)/(k:ℂ)*Y 0:=by
      calc
        _ = Q 0/2-(3/(μ:ℂ))*(Y 0/(k:ℂ)) :=by field_simp [m0] <;>ring
        _ = _ :=by rw [E0];ring
    rw [E] at T
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold actualScaledAxialCurrent
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,axialPhysicalEF,staticAxialEFFirst,axialPhysicalEFSlope,staticAxialSlope]
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
    push_cast
    field_simp [m0,f0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
