import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStaticLabTrace
import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticDualMetricActual
/-!
# Actual static dyonic potential-source to full covariant bulk solution

Use the actual static polar and axial decaying classes
at finite nonzero momentum, not a nonzero-frequency
solution divided by zero. The physically normalized lab
Hodge graph has independent scalar/vector potentials and
both invariant metric sources. The chosen genuine electric
representative solves the true static radial equations;
its same rotated physical F,J give the exact lab source and
density/current ultraviolet limits, along with the actual
complete covariant bulk equations and local potential.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure ActualStaticDyonicLabProfile (F:ExtremePhysicalFamily) (c b:ℝ)
    (R:Readout) (GYY GYA GAA h g atLab ay ρ jy:ℂ):Prop where
  fields:∃x y:ℂ,∃ψ ψd v vd Y P A Q:ℝ→ℂ,∃D DD:ℝ→EFComponents,∃E EE:ℝ→AxialEFComponents,
    let M:=metricDrivenSource F h
    let G:=extStaticElectricDrive x
    let N:=F.normalFromPair 0 M G ψ v
    StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd∧
    CoupledUV 3 F.K F.μ 0 h ((F.K:ℂ)*x) M N ψ ψd v vd∧
    StaticMixedPair ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) Y P A Q∧
    Y 0=g∧A 0=2*y∧
    extremalEnergyReadout M N=extStaticW F R*x+extStaticT R*h∧
    P 0=GYY*g+2*GYA*y∧Q 0=GYA*g+2*GAA*y∧
    Tendsto (fun u:ℝ=>(staticAxialTime (F.μ*F.q) Y P u-staticAxialTime (F.μ*F.q) Y P 0+
      ((F.μ*F.q:ℝ):ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ))
      (𝓝 ((-((F.μ*F.q:ℝ):ℂ)*(GYY*g+2*GYA*y)+(2*F.μ:ℝ)*(2*y))/3))∧
    ActualDyonicExteriorProfile F 0 (c:ℂ) (-(b:ℂ)) ψ ψd v vd Y (staticAxialSlope P) A (2*F.μ) D DD E EE∧
    ActualStaticBulkUV F
      (fun u=>rotate (c:ℂ) (-(b:ℂ))
        (combinedPhysicalPair F 0 ψ ψd v vd D (2*F.μ) Y (staticAxialSlope P) A E u))
      atLab ay ρ jy

theorem actual_static_dyonic_bulk_of_fields (F:ExtremePhysicalFamily)
    {c b:ℝ} (angle:c^2+b^2=1) {R:Readout} {GYY GYA GAA h g x y:ℂ}
    (P:ActualStaticDualLongitudinal F R h x) (T:ActualStaticDualTransverse F.μ (F.μ*F.q) GYY GYA GAA g y):
    let L:=extStaticL R
    let V:=extStaticV F R
    let Z:=scaledMetricCurrent F.μ (F.μ*F.q) GYA
    let ρ:= -(F.K:ℂ)*L*x+V*h
    let jy:=GAA*y+Z*g
    ActualStaticDyonicLabProfile F c b R GYY GYA GAA h g
      ((c:ℂ)*x+(b:ℂ)*jy/F.k) ((c:ℂ)*y-(b:ℂ)*ρ/F.k)
      ((c:ℂ)*ρ+(b:ℂ)*F.k*y) ((c:ℂ)*jy-(b:ℂ)*F.k*x):=by
  obtain ⟨ψ,ψd,v,vd,L,B,_,PE,X,Rho,EN⟩:=P.profile
  obtain ⟨Y,P,A,Q,M,Y0,A0,AE,_,_,PY,QY,_,_,TC⟩:=T.fields
  have H:(c:ℂ)^2+(-(b:ℂ))^2=1:=by
    have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
    rw [neg_sq,E]
  obtain ⟨D,DD,E,EE,UV⟩:=(actual_dyonic_static_exterior F (c:ℂ) (-(b:ℂ)) H PE AE).fields
  have U:=combined_actual_static_bulkUV F L UV.1 M UV.2.1 X Rho
  have e:2*y/2=y:=by ring
  have q:(GYA*g+2*GAA*y)/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*g=
      GAA*y+scaledMetricCurrent F.μ (F.μ*F.q) GYA*g:=by unfold scaledMetricCurrent;ring
  rw [A0,e,QY,Y0,q] at U
  exact ⟨x,y,ψ,ψd,v,vd,Y,P,A,Q,D,DD,E,EE,L,B,M,Y0,A0,EN,PY,QY,TC,UV,
    static_actual_bulkUV_rotate F U (c:ℂ) (b:ℂ)⟩

theorem actual_extremal_static_dyonic_potential_physical_bulk (F:ExtremePhysicalFamily)
    {c b:ℝ} (angle:c^2+b^2=1) (h g atLab ay:ℂ):
    ∃R:Readout,∃GYY GYA GAA:ℂ,
      let k:=F.μ*F.q
      let l:=extStaticL R
      let v:=extStaticV F R
      let Z:=scaledMetricCurrent F.μ k GYA
      let ρ:=extStaticLabDensity k l GAA v Z c b h g atLab ay
      let jy:=extStaticLabCurrent k l GAA v Z c b h g atLab ay
      labDen l GAA c b≠0∧ActualStaticDyonicLabProfile F c b R GYY GYA GAA h g atLab ay ρ jy:=by
  obtain ⟨R,GYY,GYA,GAA,_,_,_,_,E⟩:=actual_extremal_static_dual_all_angle F
  obtain ⟨P,T,det,X,Y,Rho,Jy,_,_,_⟩:=E c b angle h g atLab ay
  let k:=F.μ*F.q
  let l:=extStaticL R
  let v:=extStaticV F R
  let Z:=scaledMetricCurrent F.μ k GYA
  let x:=extStaticOrigAt k l GAA v Z c b h g atLab ay
  let y:=extStaticOrigAy k l GAA v Z c b h g atLab ay
  have ke:F.k=I*(k:ℂ):=by unfold ExtremePhysicalFamily.k k;push_cast;ring
  have k0:=physical_k_ne F
  have kK:(F.K:ℂ)=((k^2:ℝ):ℂ):=rfl
  have H:=actual_static_dyonic_bulk_of_fields F angle P T
  dsimp only at H
  have X0:(c:ℂ)*x+(b:ℂ)*(GAA*y+Z*g)/F.k=atLab:=by rw [ke];exact X
  have Y0:(c:ℂ)*y-(b:ℂ)*(-(F.K:ℂ)*l*x+v*h)/F.k=ay:=by
    rw [ke,kK]
    calc
      _ = (c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x-(b:ℂ)*v/(I*(k:ℂ))*h:=by ring
      _ = _ :=by rw [Y];ring
  have R0:(c:ℂ)*(-(F.K:ℂ)*l*x+v*h)+(b:ℂ)*F.k*y=extStaticLabDensity k l GAA v Z c b h g atLab ay:=by
    rw [ke,kK]
    calc
      _ = (c:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(b:ℂ)*I*(k:ℂ)*y:=by ring
      _ = _ :=Rho
  have J0:(c:ℂ)*(GAA*y+Z*g)-(b:ℂ)*F.k*x=extStaticLabCurrent k l GAA v Z c b h g atLab ay:=by
    rw [ke]
    calc
      _ = (c:ℂ)*(GAA*y+Z*g)-(b:ℂ)*I*(k:ℂ)*x:=by ring
      _ = _ :=Jy
  rw [X0,Y0,R0,J0] at H
  exact ⟨R,GYY,GYA,GAA,det,H⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
