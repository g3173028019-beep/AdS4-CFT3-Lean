import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinPhysical
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSignedParity
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalParity
/-!
# Direct homogeneous shear tensor in an off-diagonal polarization

Under rotation in the planar x-y directions the homogeneous
traceless tensor has an off-diagonal polarization h_zy=H.
The direct null-chart tensor kernel is used with its actual
unscaled u⁻² metric entries. Only the zy/yz Einstein pair
can be nonzero; the gauge one-form remains unperturbed.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.EFCovariant

def homogeneousTensorMatrix (H:ℂ) (i j:Fin 4):ℂ:=
  if (i=2∧j=3)∨(i=3∧j=2) then H else 0
def homogeneousTensorH (x H:ℂ) (i j:Fin 4):ℂ:=homogeneousTensorMatrix H i j/x^2
def homogeneousTensorHD (x H D:ℂ) (i j:Fin 4):ℂ:=
  homogeneousTensorMatrix D i j/x^2-2*homogeneousTensorMatrix H i j/x^3
def homogeneousTensorHDD (x H D DD:ℂ) (i j:Fin 4):ℂ:=
  homogeneousTensorMatrix DD i j/x^2-4*homogeneousTensorMatrix D i j/x^3+6*homogeneousTensorMatrix H i j/x^4
def homogeneousTensorVariation (x s H D DD:ℂ):VariationJet:=
  ⟨homogeneousTensorH x H,
    fun a i j=>if a=1 then homogeneousTensorHD x H D i j else
      efWave s 0 a*homogeneousTensorH x H i j,
    fun a b i j=>if a=1∧b=1 then homogeneousTensorHDD x H D DD i j else
      if a=1 then efWave s 0 b*homogeneousTensorHD x H D i j else
      if b=1 then efWave s 0 a*homogeneousTensorHD x H D i j else
      efWave s 0 a*efWave s 0 b*homogeneousTensorH x H i j⟩
def homogeneousTensorEinstein (b:Background) (s H D DD:ℂ) (i j:Fin 4):ℂ:=
  EinsteinVar b.a (efPhysicalMetricJet b) (homogeneousTensorVariation b.x s H D DD)
    (efFieldBackground b.a) 0 i j

def homogeneousTensorResidual (b:Background) (s H D DD:ℂ):ℂ:=
  -b.f*DD/2+H*(axialBackgroundCoef b-s/b.x)+D*(b.f/b.x-b.fp/2+s)

macro "homogeneousTensorContract" : tactic =>
  `(tactic| simp [homogeneousTensorEinstein,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareF,squareFVar,
    efPhysicalMetricJet,homogeneousTensorVariation,homogeneousTensorH,homogeneousTensorHD,
    homogeneousTensorHDD,barEF,barEFD,barEFDD,barredEFInverse,homogeneousTensorMatrix,
    efFieldBackground,efWave,mm,AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant.trans,
    trace,Fin.sum_univ_four,homogeneousTensorResidual,axialBackgroundCoef])

theorem homogeneous_tensor_direct_zy (b:Background) (s H D DD:ℂ) (a0:b.a≠0) (x0:b.x≠0):
    homogeneousTensorEinstein b s H D DD 2 3=homogeneousTensorResidual b s H D DD:=by
  homogeneousTensorContract
  field_simp [a0,x0]
  ring

theorem homogeneous_tensor_direct_vy_uy (b:Background) (s H D DD:ℂ) (a0:b.a≠0) (x0:b.x≠0):
    homogeneousTensorEinstein b s H D DD 0 3=0∧homogeneousTensorEinstein b s H D DD 1 3=0:=by
  constructor <;>homogeneousTensorContract <;>field_simp [a0,x0] <;>ring

lemma homogeneous_tensor_residual_wave (b:Background) (s H D DD:ℂ)
    (BG:axialBackgroundCoef b=0):
    homogeneousTensorResidual b s H D DD=
      -(b.f*DD+(b.fp-2*s-2*b.f/b.x)*D+2*s/b.x*H)/2:=by
  unfold homogeneousTensorResidual
  rw [BG]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
