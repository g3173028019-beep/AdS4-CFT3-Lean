import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicAdmittance
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialResponseMatrix
/-!
# Actual extremal dyonic laboratory energy response with metric drive

The physical electric-representative two-source normal matrix
and its charge Ward contact are retained before applying the
Hodge-induced source inversion. Consequently the fixed
laboratory electromagnetic-source energy coefficient is
T−S² W U V/(C²+S² L U), not the electric T alone.
All coefficients arise from genuine extremal causal waves;
the static s=0 chart and other independent metric tensor
sources are not divided through.
-/
noncomputable section
set_option maxHeartbeats 1400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def longitudinalL (s:ℂ) (R:Readout):ℂ:= -s*R.densityElectric
def longitudinalV (k ν:ℝ) (s:ℂ) (R:Readout):ℂ:=
  -I*s/(k:ℂ)*(R.densityMetric-3/(2*(ν:ℂ)*(k:ℂ)^2))
def longitudinalW (k:ℝ) (R:Readout):ℂ:= -I*(k:ℂ)*R.energyElectric
def longitudinalT (R:Readout):ℂ:=R.energyMetric

lemma physical_complex_longitudinal_currents (k ν:ℝ) (hk:k≠0) (s:ℂ) (R:Readout) (h x:ℂ):
    R.energy h (-I*(k:ℂ)*x)=longitudinalW k R*x+longitudinalT R*h ∧
    -I*s/(k:ℂ)*(R.charge h (-I*(k:ℂ)*x)-3/(2*(ν:ℂ)*(k:ℂ)^2)*h)=
      longitudinalL s R*x+longitudinalV k ν s R*h:=by
  unfold Readout.energy Readout.charge longitudinalW longitudinalT longitudinalL longitudinalV
  constructor
  · ring
  · have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
    field_simp [k0]
    ring_nf
    rw [I_sq]
    ring

def metricOrigX (L U V:ℂ) (C S:ℝ) (h Ex Ey:ℂ):ℂ:=
  ((C:ℂ)*Ex-(S:ℂ)*U*(Ey+(S:ℂ)*V*h))/labDen L U C S
def metricOrigY (L U V:ℂ) (C S:ℝ) (h Ex Ey:ℂ):ℂ:=
  ((S:ℂ)*L*Ex+(C:ℂ)*(Ey+(S:ℂ)*V*h))/labDen L U C S

theorem metric_lab_graph {L U V W T:ℂ} {C S:ℝ} (angle:C^2+S^2=1)
    (n:labDen L U C S≠0) (h Ex Ey:ℂ):
    let x:=metricOrigX L U V C S h Ex Ey
    let y:=metricOrigY L U V C S h Ex Ey
    (C:ℂ)*x+(S:ℂ)*U*y=Ex∧
    (C:ℂ)*y-(S:ℂ)*(L*x+V*h)=Ey∧
    (C:ℂ)*(L*x+V*h)+(S:ℂ)*y=
      L/labDen L U C S*Ex+labHall L U C S*Ey+(C:ℂ)*V/labDen L U C S*h∧
    (C:ℂ)*U*y-(S:ℂ)*x=
      U/labDen L U C S*Ey-labHall L U C S*Ex+(S:ℂ)*U*V/labDen L U C S*h∧
    W*x+T*h=(C:ℂ)*W/labDen L U C S*Ex-(S:ℂ)*U*W/labDen L U C S*Ey+
      (T-(S:ℂ)^2*W*U*V/labDen L U C S)*h:=by
  have E:(C:ℂ)^2+(S:ℂ)^2=1:=by exact_mod_cast angle
  dsimp only
  unfold metricOrigX metricOrigY labHall
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp [n]
    try unfold labDen
    ring
  · field_simp [n]
    try unfold labDen
    ring
  · field_simp [n]
    try unfold labDen
    linear_combination (norm:=ring) (L*Ex+(C:ℂ)*V*h)*E
  · field_simp [n]
    try unfold labDen
    linear_combination (norm:=ring) (U*Ey+(S:ℂ)*U*V*h)*E
  · field_simp [n] <;>ring

def metricDrivenSource (F:ExtremePhysicalFamily) (h:ℂ):MetricSources:=
  ⟨-h/(F.K:ℂ),0,0,0⟩
def electricDrivenSource (F:ExtremePhysicalFamily) (x:ℂ):ElectricSources:=
  ⟨-I*((F.μ*F.q:ℝ):ℂ)*x/(F.K:ℂ),0⟩

lemma metric_drive_actual_h (F:ExtremePhysicalFamily) (s h:ℂ):
    F.h s (metricDrivenSource F h)=h:=by
  unfold ExtremePhysicalFamily.h invMetric metricDrivenSource
  dsimp only
  have K:=F.K_eq
  field_simp [ofReal_ne_zero.mpr F.Kpos.ne']
  linear_combination (norm:=ring) -h*K
lemma metric_drive_actual_z (F:ExtremePhysicalFamily) (s x:ℂ):
    F.z s (electricDrivenSource F x)= -I*((F.μ*F.q:ℝ):ℂ)*x:=by
  unfold ExtremePhysicalFamily.z invElectric electricDrivenSource
  dsimp only
  have K:=F.K_eq
  field_simp [ofReal_ne_zero.mpr F.Kpos.ne']
  linear_combination (norm:=ring) I*((F.μ*F.q:ℝ):ℂ)*x*K

structure ActualMetricDrivenGraph (F:ExtremePhysicalFamily) (s:ℂ) (R:Readout) (U:ℂ)
    (h x y:ℂ):Prop where
  longitudinal:∃ψ ψd v vd:ℝ→ℂ,
    let M:=metricDrivenSource F h
    let G:=electricDrivenSource F x
    let P:=F.normalFromPair s M G ψ v
    InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd∧
      CoupledUV 3 F.K F.μ s h (-I*((F.μ*F.q:ℝ):ℂ)*x) M P ψ ψd v vd∧
      ExtremeEFDirectOn F s ψ ψd v vd∧
      extremalEnergyReadout M P=longitudinalW (F.μ*F.q) R*x+longitudinalT R*h∧
      -I*s/((F.μ*F.q:ℝ):ℂ)*extremalChargeReadout F.K F.μ M P=
        longitudinalL s R*x+longitudinalV (F.μ*F.q) F.μ s R*h
  transverse:∃Y DY A DA:ℝ→ℂ,
    MixedEF 3 F.K ((F.μ*F.q)*(2*F.μ)) s Y DY A DA∧
      Y 0=0∧A 0=y/(-s)∧ActualAxialEFCovariant (F.μ*F.q) (2*F.μ) s Y DY A∧
      canonical s A DA=U*y

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
