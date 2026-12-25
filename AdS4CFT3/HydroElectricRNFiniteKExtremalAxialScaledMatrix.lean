import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialResponseMatrix
/-!
# True scaled transverse current and shear response matrix

The common covariant Maxwell normalization uses μ/2 times
the axial master, so an arbitrary physical normalized
electric field y requires A₀=2y/(-s). The actual density
response to an independent invariant metric source g is
Z=G_YA/2−μ/k, with the exact metric displacement contact.
The electromagnetic diagonal U=G_AA/(-s) is unchanged.
The actual integrated shear stress normal coefficient
retains twice the electric master amplitude in the
off-diagonal response, and the charged Ward term.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def scaledMetricCurrent (μ k:ℝ) (GYA:ℂ):ℂ:=GYA/2-(μ:ℂ)/(k:ℂ)
def scaledShearResponse (s GYY GYA g y:ℂ):ℂ:=GYY*g+2*GYA*y/(-s)

structure ActualScaledTransverse (μ k:ℝ) (s GYY GYA GAA g y:ℂ):Prop where
  fields:∃Y DY A DA:ℝ→ℂ,MixedEF 3 (k^2) (k*(2*μ)) s Y DY A DA∧
    Y 0=g∧A 0=2*y/(-s)∧ActualAxialEFCovariant k (2*μ) s Y DY A∧
    canonical s Y DY=scaledShearResponse s GYY GYA g y∧
    canonical s A DA=GYA*g+2*GAA*y/(-s)∧
    let X:=spaceField 3 s 0 (fieldSch 3 s Y)
    let T:=timeField 3 k s 0 (fieldSch 3 s Y) (momSch 3 s Y DY)
    Tendsto (fun u:ℝ=>(T u-T 0+(k:ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 ((-(k:ℂ)*scaledShearResponse s GYY GYA g y+(2*μ:ℝ)*(2*y/(-s)))/3))∧
    Tendsto (fun u:ℝ=>(X u-X 0-ω s*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (ω s*scaledShearResponse s GYY GYA g y/3))∧
    ∃D DD:ℝ→AxialEFComponents,ActualAxialEFJets k (2*μ) s Y DY A D DD∧
      Tendsto (actualScaledAxialElectric μ k s Y DY A) (𝓝[>](0:ℝ)) (𝓝 y)∧
      Tendsto (actualScaledAxialCurrent μ k s Y DY A D) (𝓝[>](0:ℝ))
        (𝓝 (GAA/(-s)*y+scaledMetricCurrent μ k GYA*g))

theorem actual_scaled_transverse_of_matrix {μ k:ℝ} {s GYY GYA GAA:ℂ}
    (μ0:μ≠0) (μ2:μ^2=3) (hk:k≠0) (S:0≤s.re) (s0:s≠0)
    (R:∀Y D A DA:ℝ→ℂ,MixedEF 3 (k^2) (k*(2*μ)) s Y D A DA→
      canonical s Y D=GYY*Y 0+GYA*A 0∧canonical s A DA=GYA*Y 0+GAA*A 0)
    (g y:ℂ):ActualScaledTransverse μ k s GYY GYA GAA g y:=by
  have n2:(2*μ)^2=12:=by nlinarith
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  obtain ⟨Y,D,A,DA,B,Y0,A0,Sch,T0,X0,G0,G,C⟩:=
    actual_extremal_transverse_full_covariant hk n2 S s0 (g/(k:ℂ)) 0 (2*y/(-s))
  have src:Y 0=g:=by rw [Y0,mul_zero,add_zero];field_simp [k0]
  obtain ⟨CY,CA⟩:=R Y D A DA B
  rw [src,A0] at CY CA
  have CY':canonical s Y D=scaledShearResponse s GYY GYA g y:=by rw [CY];unfold scaledShearResponse;ring
  have CA':canonical s A DA=GYA*g+2*GAA*y/(-s):=by rw [CA];ring
  obtain ⟨_,T,X,W⟩:=ext_actual_transverse_cubic (X0:=0) hk n2 B
  have CT:extTimeMetricCubic k (2*μ) s Y D A=
      (-(k:ℂ)*scaledShearResponse s GYY GYA g y+(2*μ:ℝ)*(2*y/(-s)))/3:=by
    unfold extTimeMetricCubic
    rw [CY',A0]
  have CX:extSpaceMetricCubic s Y D=ω s*scaledShearResponse s GYY GYA g y/3:=by
    unfold extSpaceMetricCubic
    rw [CY']
  rw [src,CT] at T
  rw [src,CX] at X
  obtain ⟨E,EE,J,_,_⟩:=C.equations
  obtain ⟨H,Q⟩:=actual_scaled_axial_UV μ0 μ2 B J
  rw [A0] at H
  have e:-s*(2*y/(-s))/2=y:=by field_simp [s0] <;>ring
  rw [e] at H
  rw [CA',src] at Q
  have f:(GYA*g+2*GAA*y/(-s))/2-(μ:ℂ)/(k:ℂ)*g=
      GAA/(-s)*y+scaledMetricCurrent μ k GYA*g:=by unfold scaledMetricCurrent;ring
  rw [f] at Q
  exact ⟨Y,D,A,DA,B,src,A0,C,CY',CA',T,X,E,EE,J,H,Q⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
