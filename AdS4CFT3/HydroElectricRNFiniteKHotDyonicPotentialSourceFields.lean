import AdS4CFT3.HydroElectricRNFiniteKHotDyonicResponseSigns
import AdS4CFT3.HydroElectricRNFiniteKHotAxialGaugeActual
import AdS4CFT3.HydroElectricRNFiniteKActualCubic
/-!
# Actual hot source-profile normalizations in the all-frequency potential chart

The scalar and vector potential sources x,y are physical
A_t and A_y, not the axial canonical A itself. Prescribe
longitudinal invariant metric h and transverse invariant g
independently, using the original true Schwarzschild source
formulations before the regular EF transformation. The
actual longitudinal Ward contact and the transverse inverse
metric density contact give the exact potential-coordinate
coefficients in terms of the genuine two-root Green functions.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def hotMetricDrive (F:PhysicalFamily) (h:ℂ):MetricSources:=⟨-h/(F.K:ℂ),0,0,0⟩
def hotPotentialDrive (x:ℂ):ElectricSources:=⟨x,0⟩
lemma hot_metric_drive_h (F:PhysicalFamily) (s h:ℂ):F.h (hotMetricDrive F h) s=h:=by
  unfold PhysicalFamily.h invMetric hotMetricDrive
  dsimp only
  have K:=F.K_eq
  field_simp [ofReal_ne_zero.mpr F.Kpos.ne']
  linear_combination (norm:=ring) -h*K
lemma hot_potential_drive_z (F:PhysicalFamily) (s x:ℂ):F.z (hotPotentialDrive x) s=(F.K:ℂ)*x:=by
  unfold PhysicalFamily.z invElectric hotPotentialDrive
  dsimp only
  rw [F.K_eq]
  ring

def hotDensityMetric (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:=
  -(F.densities S).densityMetric+(F.a:ℂ)/(2*(F.μ:ℂ)*(F.K:ℂ))
def hotEnergyPotential (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:= (F.K:ℂ)*(F.densities S).energyElectric
def hotShearCurrent (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):ℂ:=scaledMetricCurrent F.μ (F.μ*F.q) (hotGYA F S)

lemma hot_normal_physical_of_potential (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h x:ℂ):
    let M:=hotMetricDrive F h
    let G:=hotPotentialDrive x
    let P:=F.normal S M G
    let R:=F.densities S
    P.tt=hotEnergyPotential F S*x+R.energyMetric*h∧
    -hotChargeReadout F M P= -(F.K:ℂ)*R.densityElectric*x+hotDensityMetric F S*h:=by
  dsimp only
  unfold PhysicalFamily.normal
  rw [hot_metric_drive_h,hot_potential_drive_z]
  simp only [wardReadout,fullEnergy,fullCharge,energyContact,chargeContact,hotChargeReadout,hotMetricDrive,
    hotEnergyPotential,hotDensityMetric,Readout.energy,Readout.charge]
  constructor <;>ring

lemma hot_transverse_physical_matrix (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {Y DY A DA:ℝ→ℂ} (M:MixedEF F.a ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) s Y DY A DA):
    canonical s Y DY=hotGYY F S*Y 0+hotGYA F S*A 0∧
    canonical s A DA=hotGYA F S*Y 0+hotGAA F S*A 0:=by
  have c:((F.μ*F.q)*(2*F.μ))^2=4*F.a*F.K:=by unfold PhysicalFamily.a PhysicalFamily.K;ring
  exact actual_response_matrix F.apos.le F.hot F.Kpos c S M

structure HotOriginalPotentialFields (F:PhysicalFamily) (s:ℂ) (S:s∈closedRight) (h g x y:ℂ)
    (ψ ψd v vd Y DY A DA:ℝ→ℂ):Prop where
  polar:let M:=hotMetricDrive F h
    let G:=hotPotentialDrive x
    InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd∧
    CoupledUV F.a F.K F.μ s h ((F.K:ℂ)*x) M (F.normal S M G) ψ ψd v vd∧
    FullScaledComponentSolution (quadProfile (physicalQuadInput F s ψ ψd v vd)
      (boundaryFree (originalBoundaryMetric M) (scaledBoundaryGauge F G))) (Ioo 0 1)
  axial:MixedEF F.a ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) s Y DY A DA∧Y 0=g∧A 0=2*y∧
    let k:=F.μ*F.q
    let YS:=fieldSch F.a s Y
    let AS:=fieldSch F.a s A
    let P:=momSch F.a s Y DY
    let X:=spaceField F.a s 0 YS
    let T:=timeField F.a k s 0 YS P
    AxialMetric F.a k (2*F.μ) s T X AS (timeSlope k (2*F.μ) YS AS) (spaceSlope F.a s YS) (momSch F.a s A DA)∧
    T 0=g/(k:ℂ)∧X 0=0∧AS 0=2*y∧
    (∀u∈Ioo (0:ℝ) 1,
      HasDerivAt (hotAxialGauge F.a k s X) (hotAxialGaugeSlope F.a k s X (spaceSlope F.a s YS) u) u∧
      inversePhase F.a s u*X u+I*(k:ℂ)*hotAxialGauge F.a k s X u=0∧
      inversePhase F.a s u*T u+s*hotAxialGauge F.a k s X u=hotAxialVy F.a k s Y DY u∧
      inversePhase F.a s u*T u/(f F.a u:ℂ)+hotAxialGaugeSlope F.a k s X (spaceSlope F.a s YS) u=axialEFUy k Y DY u∧
      inversePhase F.a s u*AS u=A u)
  normals:let R:=F.densities S
    let M:=hotMetricDrive F h
    let G:=hotPotentialDrive x
    let k:=F.μ*F.q
    let X:=spaceField F.a s 0 (fieldSch F.a s Y)
    let T:=timeField F.a k s 0 (fieldSch F.a s Y) (momSch F.a s Y DY)
    (F.normal S M G).tt=hotEnergyPotential F S*x+R.energyMetric*h∧
    -hotChargeReadout F M (F.normal S M G)= -(F.K:ℂ)*R.densityElectric*x+hotDensityMetric F S*h∧
    canonical s Y DY=hotGYY F S*g+2*hotGYA F S*y∧
    canonical s A DA=hotGYA F S*g+2*hotGAA F S*y∧
    Tendsto (fun u:ℝ=>(T u-g/(k:ℂ)+(k:ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ))
      (𝓝 ((-(k:ℂ)*(hotGYY F S*g+2*hotGYA F S*y)+(2*F.μ:ℝ)*(2*y))/3))∧
    Tendsto (fun u:ℝ=>(X u-ω s*g*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ))
      (𝓝 (ω s*(hotGYY F S*g+2*hotGYA F S*y)/3))

theorem actual_hot_original_potential_fields (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (h g x y:ℂ):
    ∃ψ ψd v vd Y DY A DA:ℝ→ℂ,HotOriginalPotentialFields F s S h g x y ψ ψd v vd Y DY A DA:=by
  let k:=F.μ*F.q
  let M:=hotMetricDrive F h
  let G:=hotPotentialDrive x
  have hk:k≠0:=mul_ne_zero F.μpos.ne' F.q0
  have c:(2*F.μ)^2=4*F.a:=by unfold PhysicalFamily.a;ring
  obtain ⟨ψ,ψd,v,vd,L,B,P,_,_,_⟩:=F.actual_EF_FullCovariant S M G
  rw [hot_metric_drive_h,hot_potential_drive_z] at B
  obtain ⟨Y,DY,A,DA,I,Y0,A0,AX,T0,X0,AC⟩:=actual_axial_sources F.apos.le F.hot hk c S (g/(k:ℂ)) 0 (2*y)
  have y0:Y 0=g:=by rw [Y0,mul_zero,add_zero];field_simp [ofReal_ne_zero.mpr hk]
  obtain ⟨CY,CA⟩:=hot_transverse_physical_matrix F S I
  rw [y0,A0] at CY CA
  have CY':canonical s Y DY=hotGYY F S*g+2*hotGYA F S*y:=by rw [CY];ring
  have CA':canonical s A DA=hotGYA F S*g+2*hotGAA F S*y:=by rw [CA];ring
  obtain ⟨TC,XC⟩:=actual_cubic_pair F.apos.le F.hot hk I Y0
  rw [y0] at TC XC
  unfold timeCubic at TC
  unfold spaceCubic at XC
  rw [CY',A0] at TC
  rw [CY'] at XC
  obtain ⟨N1,N2⟩:=hot_normal_physical_of_potential F S h x
  refine ⟨ψ,ψd,v,vd,Y,DY,A,DA,⟨L,B,P⟩,⟨I,y0,A0,AX,T0,X0,AC,?_⟩,N1,N2,CY',CA',TC,?_⟩
  · intro u U
    exact hotAxialGauge_equivalence F.apos.le F.hot hk c I U
  · apply XC.congr'
    filter_upwards [] with u
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
