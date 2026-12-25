import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkLabTrace
import AdS4CFT3.HydroElectricRNFiniteKExtremalScaledDualMetricGraph
/-!
# Physical all-angle extremal lab graph with actual covariant bulk witness

For arbitrary longitudinal and transverse invariant metric
sources and arbitrary normalized laboratory electric fields,
choose the genuine electric representative by the corrected
Hodge source matrix. The same two actual radial fields
combine and rotate into a full covariant dyonic exterior
solution. The actual rotated F and J ultraviolet limits
are the two imposed electric sources and the two current
rows of the verified graph, in their common μ normalization.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure ActualScaledDyonicLabProfile (F:ExtremePhysicalFamily) (s:ℂ) (c b:ℝ)
    (R:Readout) (GYY GYA GAA h g ex ey jx jy:ℂ):Prop where
  fields:∃x y:ℂ,∃ψ ψd v vd Y DY A DA:ℝ→ℂ,∃D DD:ℝ→EFComponents,∃E EE:ℝ→AxialEFComponents,
    let M:=metricDrivenSource F h
    let G:=electricDrivenSource F x
    let N:=F.normalFromPair s M G ψ v
    InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd∧
    CoupledUV 3 F.K F.μ s h (-I*((F.μ*F.q:ℝ):ℂ)*x) M N ψ ψd v vd∧
    MixedEF 3 ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) s Y DY A DA∧
    Y 0=g∧A 0=2*y/(-s)∧
    extremalEnergyReadout M N=longitudinalW (F.μ*F.q) R*x+longitudinalT R*h∧
    canonical s Y DY=scaledShearResponse s GYY GYA g y∧
    canonical s A DA=GYA*g+2*GAA*y/(-s)∧
    let X:=spaceField 3 s 0 (fieldSch 3 s Y)
    let T:=timeField 3 (F.μ*F.q) s 0 (fieldSch 3 s Y) (momSch 3 s Y DY)
    Tendsto (fun u:ℝ=>(T u-T 0+((F.μ*F.q:ℝ):ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 ((-((F.μ*F.q:ℝ):ℂ)*scaledShearResponse s GYY GYA g y+
        (2*F.μ:ℝ)*(2*y/(-s)))/3))∧
    Tendsto (fun u:ℝ=>(X u-X 0-ω s*g*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (ω s*scaledShearResponse s GYY GYA g y/3))∧
    ActualDyonicExteriorProfile F s (c:ℂ) (-(b:ℂ)) ψ ψd v vd Y DY A (2*F.μ) D DD E EE∧
    ActualScaledLabUV F.μ
      (fun u=>rotate (c:ℂ) (-(b:ℂ)) (combinedPhysicalPair F s ψ ψd v vd D (2*F.μ) Y DY A E u))
      ex ey jx jy

theorem actual_scaled_bulk_profile_from_metric_fields (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) {R:Readout} {GYY GYA GAA h g x y:ℂ}
    (P:ActualScaledLongitudinal F s R h x)
    (Q:ActualScaledTransverse F.μ (F.μ*F.q) s GYY GYA GAA g y):
    let L:=longitudinalL s R
    let V:=longitudinalV (F.μ*F.q) F.μ s R
    let U:=GAA/(-s)
    let Z:=scaledMetricCurrent F.μ (F.μ*F.q) GYA
    ActualScaledDyonicLabProfile F s c b R GYY GYA GAA h g
      ((c:ℂ)*x+(b:ℂ)*(U*y+Z*g)) ((c:ℂ)*y-(b:ℂ)*(L*x+V*h))
      ((c:ℂ)*(L*x+V*h)+(b:ℂ)*y) ((c:ℂ)*(U*y+Z*g)-(b:ℂ)*x):=by
  obtain ⟨ψ,ψd,v,vd,I,B,PE,EN,X,J,_⟩:=P.fields
  obtain ⟨Y,DY,A,DA,M,Y0,A0,AE,CY,CA,TC,XC,_,_,_,_,_⟩:=Q.fields
  have H:(c:ℂ)^2+(-(b:ℂ))^2=1:=by
    have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
    rw [neg_sq,E]
  obtain ⟨D,DD,E,EE,UV⟩:=(actual_dyonic_dynamic_exterior F (c:ℂ) (-(b:ℂ)) H PE AE).fields
  have U:=combined_actual_scaled_uv F S s0 I UV.1 M UV.2.1 X J
  rw [A0,CA,Y0] at U
  have e:-s*(2*y/(-s))/2=y:=by field_simp [s0] <;>ring
  have q:(GYA*g+2*GAA*y/(-s))/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*g=
      GAA/(-s)*y+scaledMetricCurrent F.μ (F.μ*F.q) GYA*g:=by unfold scaledMetricCurrent;ring
  rw [e,q] at U
  exact ⟨x,y,ψ,ψd,v,vd,Y,DY,A,DA,D,DD,E,EE,I,B,M,Y0,A0,EN,CY,CA,TC,XC,UV,actual_scaled_labUV_rotate U (c:ℂ) (b:ℂ)⟩

theorem actual_extremal_dyonic_metric_driven_physical_bulk (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (h g ex ey:ℂ):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      U=GAA/(-s)∧0<(longitudinalL s R).re∧0<U.re∧
      let L:=longitudinalL s R
      let V:=longitudinalV (F.μ*F.q) F.μ s R
      let Z:=scaledMetricCurrent F.μ (F.μ*F.q) GYA
      let jx:=L/labDen L U c b*ex+labHall L U c b*ey+
        (c:ℂ)*V/labDen L U c b*h-(b:ℂ)*L*Z/labDen L U c b*g
      let jy:=U/labDen L U c b*ey-labHall L U c b*ex+
        (b:ℂ)*U*V/labDen L U c b*h+(c:ℂ)*Z/labDen L U c b*g
      labDen L U c b≠0∧ActualScaledDyonicLabProfile F s c b R GYY GYA GAA h g ex ey jx jy:=by
  obtain ⟨R,U,GYY,GYA,GAA,e,Lp,Up,E⟩:=actual_scaled_extremal_dual_metric F S s0
  obtain ⟨P,Q,det,X,Y,J,K,_,_,_⟩:=E c b angle h g ex ey
  have H:=actual_scaled_bulk_profile_from_metric_fields F S s0 angle P Q
  rw [←e] at H
  dsimp only at H
  rw [X,Y,J,K] at H
  exact ⟨R,U,GYY,GYA,GAA,e,Lp,Up,det,H⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
