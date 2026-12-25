import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPotentialSourceFields
/-!
# Actual all-frequency hot dyonic source-to-bulk response graph

Use one potential-coordinate graph for the entire closed
causal half-plane, including the genuine static sector.
The determinant follows from actual master passivity and
static sign, not from assumed continuity. The same unique
electric representative source pair generates both real
physical original gauge solutions and the true rotated
covariant EF solution through the future horizon. Its actual
four UV limits and two normal coefficients are the calibrated
all-angle Schur complement with both independent metric drives.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat ExtremalAxial ExtremalLab DyonicBulk
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure ActualHotLabPotentialProfile (F:PhysicalFamily) (s:ℂ) (S:s∈closedRight) (c b:ℝ)
    (h g x y atLab ay ρ jy energy shear:ℂ):Prop where
  fields:∃ψ ψd v vd Y DY A DA:ℝ→ℂ,∃D DD:ℝ→EFComponents,∃E EE:ℝ→AxialEFComponents,
    HotOriginalPotentialFields F s S h g x y ψ ψd v vd Y DY A DA∧
    ActualHotDyonicProfile F s (c:ℂ) (-(b:ℂ)) ψ ψd v vd Y DY A (2*F.μ) D DD E EE∧
    let C:=fun u=>rotate (c:ℂ) (-(b:ℂ)) (hotCombinedPair F s ψ ψd v vd D (2*F.μ) Y DY A E u)
    ActualHotPotentialUV F C atLab ay ρ jy∧
    ActualScaledLabUV F.μ C (F.spatialWave*atLab) (-s*ay) (-s/F.spatialWave*ρ) jy∧
    (F.normal S (hotMetricDrive F h) (hotPotentialDrive x)).tt=energy∧
    canonical s Y DY=shear

theorem actual_hot_rotated_original_potentials (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) {c b:ℝ}
    (angle:c^2+b^2=1) (h g x y:ℂ):
    let R:=F.densities S
    let l:=R.densityElectric
    let u:=hotGAA F S
    let v:=hotDensityMetric F S
    let z:=hotShearCurrent F S
    let ρ:= -(F.K:ℂ)*l*x+v*h
    let jy:=u*y+z*g
    ActualHotLabPotentialProfile F s S c b h g x y
      ((c:ℂ)*x+(b:ℂ)*jy/F.spatialWave) ((c:ℂ)*y-(b:ℂ)*ρ/F.spatialWave)
      ((c:ℂ)*ρ+(b:ℂ)*F.spatialWave*y) ((c:ℂ)*jy-(b:ℂ)*F.spatialWave*x)
      (hotEnergyPotential F S*x+R.energyMetric*h) (hotGYY F S*g+2*hotGYA F S*y):=by
  obtain ⟨ψ,ψd,v,vd,Y,DY,A,DA,P⟩:=actual_hot_original_potential_fields F S h g x y
  have H:(c:ℂ)^2+(-(b:ℂ))^2=1:=by
    have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
    rw [neg_sq,E]
  have n2:(2*F.μ)^2=4*F.a:=by unfold PhysicalFamily.a;ring
  obtain ⟨D,DD,E,EE,J⟩:=actual_hot_dyonic_profile F S H n2 P.polar.1 P.axial.1
  have U:=actual_hot_potentialUV_combined F S P.polar.1 J.full.polar P.axial.1 J.full.axial P.polar.2.1
  obtain ⟨N1,N2,CY,CA,_,_⟩:=P.normals
  have xE:(F.K:ℂ)*x/(F.K:ℂ)=x:=by field_simp [ofReal_ne_zero.mpr F.Kpos.ne']
  rw [xE,P.axial.2.2.1,N2,CA,P.axial.2.1] at U
  have yE:2*y/2=y:=by ring
  have jyE:(hotGYA F S*g+2*hotGAA F S*y)/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*g=
      hotGAA F S*y+hotShearCurrent F S*g:=by unfold hotShearCurrent scaledMetricCurrent;ring
  rw [yE,jyE] at U
  have B:=actual_hot_potentialUV_rotate F U (c:ℂ) (b:ℂ)
  have C:=hot_potentialUV_electric_current F J.potential.1 B
  exact ⟨ψ,ψd,v,vd,Y,DY,A,DA,D,DD,E,EE,P,J,B,C,N1,CY⟩

/-- Main physical source-to-bulk result. The source inversion and its
    uniqueness are for true original electric representative potential
    coordinates, and the response is computed on that actual rotated
    closed covariant bulk solution. -/
theorem actual_hot_dyonic_full_potential_graph (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) {c b:ℝ}
    (angle:c^2+b^2=1) (h g atLab ay:ℂ):
    let k:=F.μ*F.q
    let R:=F.densities S
    let l:=R.densityElectric
    let u:=hotGAA F S
    let v:=hotDensityMetric F S
    let z:=hotShearCurrent F S
    let w:=hotEnergyPotential F S
    let t:=R.energyMetric
    let m:=hotGYY F S
    let n:=2*hotGYA F S
    let x:=extStaticOrigAt k l u v z c b h g atLab ay
    let y:=extStaticOrigAy k l u v z c b h g atLab ay
    labDen l u c b≠0∧
    ActualHotLabPotentialProfile F s S c b h g x y atLab ay
      (extStaticLabDensity k l u v z c b h g atLab ay) (extStaticLabCurrent k l u v z c b h g atLab ay)
      (extStaticLabEnergy k l u v z w t c b h g atLab ay) (extStaticLabShear k l u v z m n c b h g atLab ay)∧
    (∀x' y':ℂ,(c:ℂ)*x'+(b:ℂ)*(u*y'+z*g)/F.spatialWave=atLab→
      (c:ℂ)*y'-(b:ℂ)*(-(F.K:ℂ)*l*x'+v*h)/F.spatialWave=ay→x'=x∧y'=y):=by
  let k:=F.μ*F.q
  let R:=F.densities S
  let l:=R.densityElectric
  let u:=hotGAA F S
  let v:=hotDensityMetric F S
  let z:=hotShearCurrent F S
  let w:=hotEnergyPotential F S
  let t:=R.energyMetric
  let m:=hotGYY F S
  let n:=2*hotGYA F S
  let x:=extStaticOrigAt k l u v z c b h g atLab ay
  let y:=extStaticOrigAy k l u v z c b h g atLab ay
  have hk:k≠0:=mul_ne_zero F.μpos.ne' F.q0
  have qE:F.spatialWave=I*(k:ℂ):=physical_hot_wave F
  have KE:(F.K:ℂ)=(k^2:ℝ):=rfl
  have q0:=physical_hot_wave_ne F
  have d:labDen l u c b≠0:=hot_potential_den_nonzero F S angle
  obtain ⟨X,Y⟩:=ext_static_potential_source_inverse (v:=v) (z:=z) hk d h g atLab ay
  obtain ⟨J,K,E,T⟩:=ext_static_dual_normal_readout (v:=v) (z:=z) (w:=w) (t:=t) (m:=m) (n:=n) hk d angle h g atLab ay
  have A:=actual_hot_rotated_original_potentials F S angle h g x y
  change ActualHotLabPotentialProfile F s S c b h g x y
      ((c:ℂ)*x+(b:ℂ)*(u*y+z*g)/F.spatialWave)
      ((c:ℂ)*y-(b:ℂ)*(-(F.K:ℂ)*l*x+v*h)/F.spatialWave)
      ((c:ℂ)*(-(F.K:ℂ)*l*x+v*h)+(b:ℂ)*F.spatialWave*y)
      ((c:ℂ)*(u*y+z*g)-(b:ℂ)*F.spatialWave*x) (w*x+t*h) (m*g+n*y) at A
  have YE:(c:ℂ)*y-(b:ℂ)*(-(F.K:ℂ)*l*x+v*h)/F.spatialWave=ay:=by
    rw [qE,KE]
    change (c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x=ay+(b:ℂ)*v/(I*(k:ℂ))*h at Y
    linear_combination (norm:=ring) Y
  have J':(c:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(b:ℂ)*(I*(k:ℂ))*y=extStaticLabDensity k l u v z c b h g atLab ay:=by
    simpa only [mul_assoc,x,y] using J
  have K':(c:ℂ)*(u*y+z*g)-(b:ℂ)*(I*(k:ℂ))*x=extStaticLabCurrent k l u v z c b h g atLab ay:=by
    simpa only [mul_assoc,x,y] using K
  rw [YE,qE,KE,X,J',K',E,T] at A
  refine ⟨d,A,?_⟩
  intro x' y' X' Y'
  apply ext_static_potential_source_unique (k:=k) hk d
  · simpa [qE] using X'
  · rw [qE,KE] at Y'
    linear_combination (norm:=ring) Y'

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
