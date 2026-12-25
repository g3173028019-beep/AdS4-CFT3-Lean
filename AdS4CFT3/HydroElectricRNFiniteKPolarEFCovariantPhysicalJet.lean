import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellDensity
/-!
# Specialization of the full curvature jet to genuine EF coordinates

The metric here is the actual unscaled tensor u^{-2} `barEF`.
The radial first and second derivatives include the derivatives
of this conformal factor. Every mixed time/radial/space partial
carries the corresponding physical Fourier multiplier. Neither
background nor linearized EF inverse divides the blackening f.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

def barEFDD (b:Background) (i j:I):ℂ:=
  if i=0∧j=0 then -b.fpp else 0

def efPhysicalMetricJet (b:Background):MetricJet:=
  ⟨fun i j=>barEF b i j/b.x^2,
    fun i j=>b.x^2*barredEFInverse b.f i j,
    fun a i j=>if a=1 then barEFD b i j/b.x^2-2*barEF b i j/b.x^3 else 0,
    fun a c i j=>if a=1∧c=1 then
      barEFDD b i j/b.x^2-4*barEFD b i j/b.x^3+6*barEF b i j/b.x^4 else 0⟩

def efWave (s k:ℂ) (i:I):ℂ:=if i=0 then s else if i=2 then k else 0

def efUnscaledH (x:ℂ) (e:EFComponents) (i j:I):ℂ:=
  efMetricPert e i j/x^2

def efUnscaledHD (x:ℂ) (e d:EFComponents) (i j:I):ℂ:=
  efMetricPert d i j/x^2-2*efMetricPert e i j/x^3

def efUnscaledHDD (x:ℂ) (e d dd:EFComponents) (i j:I):ℂ:=
  efMetricPert dd i j/x^2-4*efMetricPert d i j/x^3+6*efMetricPert e i j/x^4

def efPhysicalVariationJet (x s k:ℂ) (e d dd:EFComponents):VariationJet:=
  ⟨efUnscaledH x e,
    fun a i j=>if a=1 then efUnscaledHD x e d i j
      else efWave s k a*efUnscaledH x e i j,
    fun a c i j=>if a=1∧c=1 then efUnscaledHDD x e d dd i j else
      if a=1 then efWave s k c*efUnscaledHD x e d i j else
      if c=1 then efWave s k a*efUnscaledHD x e d i j else
      efWave s k a*efWave s k c*efUnscaledH x e i j⟩

/-- The null EF metric is nondegenerate for any blackening
value, including the exact horizon, as long as u≠0. -/
theorem efPhysicalInverse (b:Background) (x0:b.x≠0) (i j:I):
    mm (efPhysicalMetricJet b).g (efPhysicalMetricJet b).W i j=
      (if i=j then 1 else 0):=by
  have E:=barredEF_inverse b i j
  unfold mm efPhysicalMetricJet
  change (∑l:I,barEF b i l/b.x^2*(b.x^2*barredEFInverse b.f l j))=_
  rw [←E]
  unfold efMatMul
  apply Finset.sum_congr rfl
  intro l _
  field_simp [x0]

/-- Direct covariant EF Einstein variation, not the Schwarzschild
coordinate residual previously used in the master reconstruction. -/
def efEinsteinResidual (b:Background) (s k:ℂ) (e d dd:EFComponents) (i j:I):ℂ:=
  EinsteinVar b.a (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd)
    (efFieldBackground b.a) (efFieldPert s k e d) i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
