import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
import AdS4CFT3.HydroElectricRNHomogeneousStaticMaster
/-!
# Actual zero-momentum hot optical analytic function and Drude residue

The charged homogeneous optical Dirichlet problem is
nonsingular throughout the whole closed causal frequency
plane including zero. Its canonical response is continuous
relative to this domain, holomorphic in the open half-plane,
and equals the exact static solution at zero. Thus the actual
homogeneous conductivity has the exactly determined
positive Drude residue, with no limiting-momentum argument.
-/
noncomputable section
set_option maxHeartbeats 180000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical

def opticalGreen (a:ℝ) (ha:0≤a) (hot:a<3):ℂ→ℂ:=greenCurve a 0 0 ha hot
def opticalSigma (a:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=opticalGreen a ha hot s/(-s)

lemma optical_source_curve_ne {a:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    sourceCurve a 0 0 ha hot s≠0:=by
  rw [(actual_readouts (K:=0) (c:=0) ha hot S).1]
  exact optical_source_ne ha hot S

theorem actual_optical_green_regular {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (opticalGreen a ha hot) closedRight ∧
      DifferentiableOn ℂ (opticalGreen a ha hot) openRight:=by
  exact ⟨((slope_closed ha hot).div (source_closed ha hot)
      (fun s S=>optical_source_curve_ne ha hot S)).sub continuousOn_id,
    ((slope_hol ha hot).div (source_hol ha hot)
      (fun s S=>optical_source_curve_ne ha hot (open_closed S))).sub differentiableOn_id⟩

theorem actual_optical_green_source {a:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    ∃L D:ℝ→ℂ,RegularEF a 0 0 s L D∧L 0=1∧canonical s L D=opticalGreen a ha hot s:=by
  obtain ⟨A,_,_⟩:=incoming_spec (K:=0) (c:=0) ha hot S 1
  let G:=incomingField (K:=0) (c:=0) ha hot S 1
  let GD:=incomingSlope (K:=0) (c:=0) ha hot S 1
  have g0:G 0≠0:=optical_source_ne ha hot S
  let L:=fun u=>(G 0)⁻¹*G u
  let D:=fun u=>(G 0)⁻¹*GD u
  have E:L 0=1:=inv_mul_cancel₀ g0
  refine ⟨L,D,A.scale (G 0)⁻¹,E,?_⟩
  unfold opticalGreen greenCurve canonical
  have X:=actual_readouts (K:=0) (c:=0) ha hot S
  rw [E,X.1,X.2]
  change (G 0)⁻¹*GD 0-s*1=GD 0/G 0-s
  ring

theorem actual_optical_green_static {a:ℝ} (ha:0≤a) (hot:a<3):
    opticalGreen a ha hot 0=-(HomogeneousStatic.gamma a:ℂ):=by
  obtain ⟨L,D,R,L0,H⟩:=actual_optical_green_source ha hot (s:=0) (by simp [closedRight])
  have E: D 0=-(HomogeneousStatic.gamma a:ℂ)*1:=
    (HomogeneousStatic.static_master_slope ha hot R L0).1
  rw [←H]
  simp [canonical,E]


end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
