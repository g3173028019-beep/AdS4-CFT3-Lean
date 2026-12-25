import AdS4CFT3.HydroElectricRNFiniteKHotDyonicFullClosed
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledUV
/-! Actual finite-temperature common covariant transverse UV coefficients: E_y=−s A₀/2 and J_y=canonical/2−μ Y₀/k, including the inverse-metric term at arbitrary shear drive and a=μ². -/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

def hotScaledAxialElectric (a μ k:ℝ) (s:ℂ) (Y D A:ℝ→ℂ) (u:ℝ):ℂ:=
  -s*(hotAxialPhysicalEF a k (2*μ) s Y D A u).gaugeY/(μ:ℂ)
def hotScaledAxialCurrent (a μ k:ℝ) (s:ℂ) (Y D A:ℝ→ℂ)
    (E:ℝ→AxialEFComponents) (u:ℝ):ℂ:=
  axialOddDensity (a:ℂ) (f a u:ℂ) s (I*(k:ℂ)) (hotAxialPhysicalEF a k (2*μ) s Y D A u) (E u) 1 3/(μ:ℂ)

lemma hot_axial_EFVy_UV_limit {a k:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)) (H:ContinuousOn D (Icc 0 1)):
    Tendsto (hotAxialVy a k s Y D) (𝓝[>](0:ℝ)) (𝓝 (Y 0/(k:ℂ))):=by
  have y:=axial_static_uv_cont (C.mono Ico_subset_Icc_self)
  have d:=axial_static_uv_cont (H.mono Ico_subset_Icc_self)
  have x:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun u:ℝ=>(u:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have fL:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have T:=(((fL.add (x.const_mul s)).mul y).sub ((x.mul fL).mul d)).div_const (k:ℂ)
  simp only [mul_zero,add_zero,one_mul,zero_mul,sub_zero] at T
  apply T.congr'
  filter_upwards [] with u
  unfold hotAxialVy
  ring

theorem actual_hot_scaled_axial_UV {a μ k:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (μ0:μ≠0) (μ2:μ^2=a)
    (M:MixedEF a (k^2) (k*(2*μ)) s Y DY A DA)
    {D DD:ℝ→AxialEFComponents} (J:ClosedAxialJets (hotAxialPhysicalEF a k (2*μ) s Y DY A) D DD):
    Tendsto (hotScaledAxialElectric a μ k s Y DY A) (𝓝[>](0:ℝ)) (𝓝 (-s*A 0/2))∧
    Tendsto (hotScaledAxialCurrent a μ k s Y DY A D) (𝓝[>](0:ℝ))
      (𝓝 (canonical s A DA/2-(μ:ℂ)/(k:ℂ)*Y 0)):=by
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have m2:(μ:ℂ)^2=(a:ℂ):=by exact_mod_cast μ2
  have al:=axial_static_uv_cont (M.photonC.mono Ico_subset_Icc_self)
  have d:=axial_static_uv_cont (M.electricC.mono Ico_subset_Icc_self)
  have t:=hot_axial_EFVy_UV_limit (a:=a) (k:=k) (s:=s) M.fieldC M.shearC
  have fL:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  constructor
  · have H:=al.const_mul (-s/2)
    rw [show -s/2*A 0= -s*A 0/2 by ring] at H
    apply H.congr'
    filter_upwards [] with u
    unfold hotScaledAxialElectric hotAxialPhysicalEF
    push_cast
    field_simp [m0] <;>ring
  · have C:=(((fL.mul (d.const_mul ((μ:ℂ)/2))).sub ((al.const_mul ((μ:ℂ)/2)).const_mul s)).sub
        (t.const_mul (a:ℂ))).div_const (μ:ℂ)
    have U:(1*((μ:ℂ)/2*DA 0)-s*((μ:ℂ)/2*A 0)-(a:ℂ)*(Y 0/(k:ℂ)))/(μ:ℂ)=
        canonical s A DA/2-(μ:ℂ)/(k:ℂ)*Y 0:=by
      have e:(a:ℂ)/(μ:ℂ)=(μ:ℂ):=((eq_div_iff m0).mpr (by simpa [pow_two] using m2)).symm
      calc
        _ = (DA 0-s*A 0)/2-((a:ℂ)/(μ:ℂ))*(Y 0/(k:ℂ)) :=by field_simp [m0] <;>ring
        _ = _ :=by rw [e];unfold canonical;ring
    rw [U] at C
    apply C.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,_,_,AD,_,_,_,_⟩:=M.equation u U
    have H:HasDerivAt (fun v=>(μ:ℂ)/2*A v) (D u).gaugeY u:=by
      have E0:HasDerivAt (fun v=>((2*μ:ℝ):ℂ)/4*A v) (D u).gaugeY u:=(J.all 2).slope u U
      have E:HasDerivAt (fun v=>(2*(μ:ℂ))/4*A v) (D u).gaugeY u:=by
        simpa only [ofReal_mul,ofReal_ofNat] using E0
      have e:(2*(μ:ℂ))/4=(μ:ℂ)/2:=by ring
      simpa [e] using E
    have e:(D u).gaugeY=(μ:ℂ)/2*DA u:=H.unique (AD.const_mul ((μ:ℂ)/2))
    unfold hotScaledAxialCurrent
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,hotAxialPhysicalEF,e]
    push_cast
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
