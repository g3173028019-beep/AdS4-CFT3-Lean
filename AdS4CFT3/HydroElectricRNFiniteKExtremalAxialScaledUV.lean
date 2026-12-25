import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseUVActualCubic
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticBVP
/-!
# Physical common-normalization transverse UV sources and displacement

The axial master A does not have the same normalization as
the polar covariant Maxwell one-form. In the physical
a=3 normalization, B=n A/4=μ A/2 with n=2μ, μ²=3.
For arbitrary nonzero invariant shear source g=Y₀ the
actual raised-density current also includes the metric
contact −3 h_vy. Derive the actual ultraviolet limits
directly from the true exterior gauge derivatives and
mixed regular solution, without replacing them with
the unit-master canonical normal coefficient alone.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.Extremal

def actualScaledAxialElectric (μ k:ℝ) (s:ℂ) (Y D A:ℝ→ℂ) (u:ℝ):ℂ:=
  -s*(axialPhysicalEF k (2*μ) s Y D A u).gaugeY/(μ:ℂ)
def actualScaledAxialCurrent (μ k:ℝ) (s:ℂ) (Y D A:ℝ→ℂ)
    (E:ℝ→AxialEFComponents) (u:ℝ):ℂ:=
  axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ)) (axialPhysicalEF k (2*μ) s Y D A u) (E u) 1 3/(μ:ℂ)

lemma axial_EFVy_UV_limit {k:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)) (H:ContinuousOn D (Icc 0 1)):
    Tendsto (axialEFVy k s Y D) (𝓝[>](0:ℝ)) (𝓝 (Y 0/(k:ℂ))):=by
  have y:=axial_static_uv_cont (C.mono Ico_subset_Icc_self)
  have d:=axial_static_uv_cont (H.mono Ico_subset_Icc_self)
  have x:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun u:ℝ=>(u:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have fL:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have T:=(((fL.add (x.const_mul s)).mul y).sub ((x.mul fL).mul d)).div_const (k:ℂ)
  simp only [mul_zero,add_zero,one_mul,zero_mul,sub_zero] at T
  apply T.congr'
  filter_upwards [] with u
  unfold axialEFVy
  ring

theorem actual_scaled_axial_UV {μ k:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (μ0:μ≠0) (μ2:μ^2=3)
    (M:MixedEF 3 (k^2) (k*(2*μ)) s Y DY A DA)
    {D DD:ℝ→AxialEFComponents} (J:ActualAxialEFJets k (2*μ) s Y DY A D DD):
    Tendsto (actualScaledAxialElectric μ k s Y DY A) (𝓝[>](0:ℝ)) (𝓝 (-s*A 0/2))∧
    Tendsto (actualScaledAxialCurrent μ k s Y DY A D) (𝓝[>](0:ℝ))
      (𝓝 (canonical s A DA/2-(μ:ℂ)/(k:ℂ)*Y 0)):=by
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have m2:(μ:ℂ)^2=3:=by exact_mod_cast μ2
  have a:=axial_static_uv_cont (M.photonC.mono Ico_subset_Icc_self)
  have d:=axial_static_uv_cont (M.electricC.mono Ico_subset_Icc_self)
  have t:=axial_EFVy_UV_limit (k:=k) (s:=s) M.fieldC M.shearC
  have fL:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  constructor
  · have H:=a.const_mul (-s/2)
    rw [show -s/2*A 0= -s*A 0/2 by ring] at H
    apply H.congr'
    filter_upwards [] with u
    unfold actualScaledAxialElectric axialPhysicalEF
    push_cast
    field_simp [m0] <;>ring
  · have C:=(((fL.mul (d.const_mul ((μ:ℂ)/2))).sub ((a.const_mul ((μ:ℂ)/2)).const_mul s)).sub
        (t.const_mul (3:ℂ))).div_const (μ:ℂ)
    have U:(1*((μ:ℂ)/2*DA 0)-s*((μ:ℂ)/2*A 0)-3*(Y 0/(k:ℂ)))/(μ:ℂ)=
        canonical s A DA/2-(μ:ℂ)/(k:ℂ)*Y 0:=by
      have e:(3:ℂ)/(μ:ℂ)=(μ:ℂ):=((eq_div_iff m0).mpr (by simpa [pow_two] using m2)).symm
      calc
        _ = (DA 0-s*A 0)/2-(3/(μ:ℂ))*(Y 0/(k:ℂ)) :=by field_simp [m0] <;>ring
        _ = _ :=by rw [e];unfold canonical;ring
    rw [U] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,_,_,AD,_,_,_,_⟩:=M.equation u U
    have H:HasDerivAt (fun v=>(μ:ℂ)/2*A v) (D u).gaugeY u:=by
      have E:=J.gaugeD u U 3
      have e:(2*(μ:ℂ))/4=(μ:ℂ)/2:=by ring
      simpa [axialOddGauge,axialPhysicalEF,e] using E
    have e:(D u).gaugeY=(μ:ℂ)/2*DA u:=H.unique (AD.const_mul ((μ:ℂ)/2))
    unfold actualScaledAxialCurrent
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,axialPhysicalEF,e]
    push_cast
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
