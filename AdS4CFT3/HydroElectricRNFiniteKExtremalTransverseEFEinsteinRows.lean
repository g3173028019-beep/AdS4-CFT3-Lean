import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFMaxwell
/-!
# Genuine odd-sector covariant Einstein rows in the EF chart

The full arbitrary-matrix curvature kernel computes the
three independent odd rows (vy,uy,zy), including the true
physical conformal factor and varied Maxwell one-form. The
background identity 3−3f+uf'−au⁴=0 later removes the common
RN coefficient. These are off-shell direct contractions, not
the earlier Schwarzschild-gauge equations.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.EFCovariant

def axialOddUnscaledH (x:ℂ) (e:AxialEFComponents) (i j:Fin 4):ℂ:=
  axialOddMetric e i j/x^2
def axialOddUnscaledHD (x:ℂ) (e d:AxialEFComponents) (i j:Fin 4):ℂ:=
  axialOddMetric d i j/x^2-2*axialOddMetric e i j/x^3
def axialOddUnscaledHDD (x:ℂ) (e d dd:AxialEFComponents) (i j:Fin 4):ℂ:=
  axialOddMetric dd i j/x^2-4*axialOddMetric d i j/x^3+6*axialOddMetric e i j/x^4
def axialOddVariation (x s k:ℂ) (e d dd:AxialEFComponents):VariationJet:=
  ⟨axialOddUnscaledH x e,
    fun a i j=>if a=1 then axialOddUnscaledHD x e d i j else efWave s k a*axialOddUnscaledH x e i j,
    fun a b i j=>if a=1∧b=1 then axialOddUnscaledHDD x e d dd i j else
      if a=1 then efWave s k b*axialOddUnscaledHD x e d i j else
      if b=1 then efWave s k a*axialOddUnscaledHD x e d i j else
      efWave s k a*efWave s k b*axialOddUnscaledH x e i j⟩
def axialOddEinstein (b:Background) (s k:ℂ) (e d dd:AxialEFComponents) (i j:Fin 4):ℂ:=
  EinsteinVar b.a (efPhysicalMetricJet b) (axialOddVariation b.x s k e d dd)
    (efFieldBackground b.a) (axialOddField s k e d) i j

def axialBackgroundCoef (b:Background):ℂ:=
  -b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x+3/b.x^2
def axialEinsteinVY (b:Background) (s k:ℂ) (e d dd:AxialEFComponents):ℂ:=
  -2*e.gaugeY*s*b.x^2+2*d.gaugeY*b.f*b.x^2+b.f*s*d.uy/2-b.f*dd.vy/2+
    e.uy*(-b.f*s/b.x-s^2/2)+e.vy*(axialBackgroundCoef b-k^2/2)+
    d.vy*(b.f/b.x+s/2)
def axialEinsteinUY (b:Background) (s k:ℂ) (e d dd:AxialEFComponents):ℂ:=
  2*d.gaugeY*b.x^2+s*d.uy/2+
    e.uy*(axialBackgroundCoef b-k^2/2-s/b.x)+d.vy/b.x-dd.vy/2
def axialEinsteinZY (b:Background) (s k:ℂ) (e d:AxialEFComponents):ℂ:=
  b.f*k*d.uy/2+k*e.vy/b.x-k*d.vy/2+
    e.uy*(-b.f*k/b.x+b.fp*k/2-k*s/2)

macro "axialEinsteinContract" : tactic =>
  `(tactic| simp [axialOddEinstein,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,axialOddVariation,axialOddUnscaledH,axialOddUnscaledHD,
    axialOddUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,axialOddMetric,
    axialOddGauge,efFieldBackground,axialOddField,axialOddPartial,efWave,mm,
    AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant.trans,trace,Fin.sum_univ_four,axialEinsteinVY,axialEinsteinUY,
    axialEinsteinZY,axialBackgroundCoef])

theorem axial_einstein_vy_direct (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    axialOddEinstein b s k e d dd 0 3=axialEinsteinVY b s k e d dd:=by
  axialEinsteinContract
  field_simp [a0,x0]
  ring

theorem axial_einstein_uy_direct (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    axialOddEinstein b s k e d dd 1 3=axialEinsteinUY b s k e d dd:=by
  axialEinsteinContract
  field_simp [a0,x0]
  ring

theorem axial_einstein_zy_direct (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    axialOddEinstein b s k e d dd 2 3=axialEinsteinZY b s k e d:=by
  axialEinsteinContract
  field_simp [a0,x0]
  ring

/-- The usual Einstein rows may be represented by the
actual shear v'-su and its true first derivative. -/
lemma axial_einstein_vy_constraint (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (BG:axialBackgroundCoef b=0):
    axialEinsteinVY b s k e d dd-b.f*axialEinsteinUY b s k e d dd=
      -2*e.gaugeY*s*b.x^2+s*(d.vy-s*e.uy)/2+
        k^2*(b.f*e.uy-e.vy)/2:=by
  unfold axialEinsteinVY axialEinsteinUY
  rw [BG]
  ring
lemma axial_einstein_uy_constraint (b:Background) (s k:ℂ) (e d dd:AxialEFComponents)
    (BG:axialBackgroundCoef b=0):
    axialEinsteinUY b s k e d dd=
      2*d.gaugeY*b.x^2-(dd.vy-s*d.uy)/2+(d.vy-s*e.uy)/b.x-k^2*e.uy/2:=by
  unfold axialEinsteinUY
  rw [BG];ring
lemma axial_einstein_zy_constraint (b:Background) (s k:ℂ) (e d:AxialEFComponents):
    axialEinsteinZY b s k e d=k/2*(b.f*d.uy+2*(e.vy-b.f*e.uy)/b.x-
      (d.vy-s*e.uy)+(b.fp-2*s)*e.uy):=by
  unfold axialEinsteinZY
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
