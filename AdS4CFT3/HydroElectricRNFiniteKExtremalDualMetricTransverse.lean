import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseUVActualCubic
import AdS4CFT3.HydroElectricRNFiniteKExtremalDualMetricLabGraph
/-!
# True independent transverse invariant metric and electric drive

For each arbitrary invariant shear g and electric y,
the genuine extremal mixed Dirichlet profile has source
Y₀=g, A₀=y/(−s). Its true canonical photon coefficient
is U y+Z g, while its canonical shear coefficient is
GYY g+GYA y/(−s). The actual Schwarzschild integrated
cubic stress coefficient includes the n A₀ charged
contact, and the same full ingoing EF field solves all
physical covariant equations. This is the transverse
input to the exact two-metric-drive Hodge graph.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open ExtremalAxial

def dualShearCanonical (s GYY GYA g y:ℂ):ℂ:=GYY*g+GYA*(y/(-s))
def dualPhotonCanonical (s GYA GAA g y:ℂ):ℂ:=GYA*g+GAA/(-s)*y
def dualTimeCubic (k n:ℝ) (s GYY GYA g y:ℂ):ℂ:=
  (-(k:ℂ)*dualShearCanonical s GYY GYA g y+(n:ℂ)*y/(-s))/3
def dualSpaceCubic (s GYY GYA g y:ℂ):ℂ:=ω s*dualShearCanonical s GYY GYA g y/3

structure ActualDualTransverse (k n:ℝ) (s GYY GYA GAA g y:ℂ):Prop where
  profile:∃Y D A DA:ℝ→ℂ,
    MixedEF 3 (k^2) (k*n) s Y D A DA∧Y 0=g∧A 0=y/(-s)∧
    ActualAxialEFCovariant k n s Y D A∧
    canonical s Y D=dualShearCanonical s GYY GYA g y∧
    canonical s A DA=dualPhotonCanonical s GYA GAA g y∧
    let YS:=fieldSch 3 s Y
    let AS:=fieldSch 3 s A
    let P:=momSch 3 s Y D
    let Q:=momSch 3 s A DA
    let T:=timeField 3 k s 0 YS P
    let X:=spaceField 3 s 0 YS
    AxialMetric 3 k n s T X AS (timeSlope k n YS AS) (spaceSlope 3 s YS) Q∧
    T 0=g/(k:ℂ)∧X 0=0∧AS 0=y/(-s)∧
    HasDerivWithinAt AS (dualPhotonCanonical s GYA GAA g y) (Ici 0) 0∧
    Tendsto (fun u:ℝ=>(T u-T 0+(k:ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (dualTimeCubic k n s GYY GYA g y))∧
    Tendsto (fun u:ℝ=>(X u-X 0-ω s*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (dualSpaceCubic s GYY GYA g y))
  ward:ω s*dualTimeCubic k n s GYY GYA g y+(k:ℂ)*dualSpaceCubic s GYY GYA g y=
    (n:ℂ)*ω s*(y/(-s))/3

theorem actual_extremal_dual_transverse_of_matrix {k n:ℝ} {s GYY GYA GAA:ℂ}
    (hk:k≠0) (ch:n^2=12) (S:0≤s.re) (s0:s≠0)
    (R:∀Y D A DA:ℝ→ℂ,MixedEF 3 (k^2) (k*n) s Y D A DA→
      canonical s Y D=GYY*Y 0+GYA*A 0∧canonical s A DA=GYA*Y 0+GAA*A 0)
    (g y:ℂ):ActualDualTransverse k n s GYY GYA GAA g y:=by
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  obtain ⟨Y,D,A,DA,B,Y0,A0,Sch,T0,X0,AS0,G,C⟩:=
    actual_extremal_transverse_full_covariant hk ch S s0 (g/(k:ℂ)) 0 (y/(-s))
  have src:Y 0=g:=by rw [Y0,mul_zero,add_zero];field_simp [k0]
  obtain ⟨SY,SA⟩:=R Y D A DA B
  rw [src,A0] at SY SA
  have SY':canonical s Y D=dualShearCanonical s GYY GYA g y:=SY
  have SA':canonical s A DA=dualPhotonCanonical s GYA GAA g y:=by
    rw [SA];unfold dualPhotonCanonical;ring
  obtain ⟨P0,TC,XC,W⟩:=ext_actual_transverse_cubic (X0:=0) hk ch B
  have t:extTimeMetricCubic k n s Y D A=dualTimeCubic k n s GYY GYA g y:=by
    unfold extTimeMetricCubic dualTimeCubic
    rw [SY',A0]
    ring
  have x:extSpaceMetricCubic s Y D=dualSpaceCubic s GYY GYA g y:=by
    unfold extSpaceMetricCubic dualSpaceCubic
    rw [SY']
  rw [SA'] at P0
  rw [src,t] at TC
  rw [src,x] at XC
  refine ⟨⟨Y,D,A,DA,B,src,A0,C,SY',SA',Sch,T0,X0,AS0,P0,TC,XC⟩,?_⟩
  unfold dualTimeCubic dualSpaceCubic
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
