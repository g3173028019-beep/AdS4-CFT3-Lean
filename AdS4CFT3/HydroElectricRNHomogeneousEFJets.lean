import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUUPhysical
/-!
# Homogeneous q=0 physical RN polarization in the true EF chart

The finite-momentum polar gauge used divisions by the spatial
wave number, so it cannot be continued to q=0 by simply setting
that number to zero. At homogeneous nonzero frequency the
regular EF vector gauge instead retains h_vz and the gauge
component A_z. The independent tensor polarization is
h_zz=−h_yy. All these fields are kept in the complete
covariant metric and Maxwell variation, without any inverse
momentum or frequency in the field equations.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

structure Fields where
  B:ℂ
  H:ℂ
  L:ℂ

def metric (e:Fields) (i j:Fin 4):ℂ:=
  if (i=0∧j=2)∨(i=2∧j=0) then e.B else
  if i=2∧j=2 then e.H else
  if i=3∧j=3 then -e.H else 0

def gauge (e:Fields) (i:Fin 4):ℂ:=if i=2 then e.L else 0

def wave (s:ℂ) (i:Fin 4):ℂ:=if i=0 then s else 0

def h (x:ℂ) (e:Fields) (i j:Fin 4):ℂ:=metric e i j/x^2
def hd (x:ℂ) (e d:Fields) (i j:Fin 4):ℂ:=
  metric d i j/x^2-2*metric e i j/x^3
def hdd (x:ℂ) (e d dd:Fields) (i j:Fin 4):ℂ:=
  metric dd i j/x^2-4*metric d i j/x^3+6*metric e i j/x^4

def variation (x s:ℂ) (e d dd:Fields):VariationJet:=
  ⟨h x e,
    fun a i j=>if a=1 then hd x e d i j else wave s a*h x e i j,
    fun a c i j=>if a=1∧c=1 then hdd x e d dd i j else
      if a=1 then wave s c*hd x e d i j else
      if c=1 then wave s a*hd x e d i j else wave s a*wave s c*h x e i j⟩

def gaugePartial (s:ℂ) (e d:Fields) (i j:Fin 4):ℂ:=
  if i=1 then gauge d j else wave s i*gauge e j
def fieldPert (s:ℂ) (e d:Fields) (i j:Fin 4):ℂ:=
  gaugePartial s e d i j-gaugePartial s e d j i

def residual (b:Background) (s:ℂ) (e d dd:Fields) (i j:Fin 4):ℂ:=
  EinsteinVar b.a (efPhysicalMetricJet b) (variation b.x s e d dd)
    (efFieldBackground b.a) (fieldPert s e d) i j

def inversePert (f:ℂ) (e:Fields) (i j:Fin 4):ℂ:=
  -mm (mm (barredEFInverse f) (metric e)) (barredEFInverse f) i j
def volumePert (f:ℂ) (e:Fields):ℂ:=
  trace (mm (barredEFInverse f) (metric e))/2

lemma volumePert_zero (f:ℂ) (e:Fields):volumePert f e=0:=by
  simp [volumePert,trace,mm,barredEFInverse,metric,Fin.sum_univ_four]

def densityPert (a f s:ℂ) (e d:Fields) (i j:Fin 4):ℂ:=
  let W:=barredEFInverse f
  let D:=inversePert f e
  let F:=efFieldBackground a
  mm (mm W (fieldPert s e d)) W i j+
  mm (mm D F) W i j+mm (mm W F) D i j+
  volumePert f e*mm (mm W F) W i j

/-- The homogeneous tensor mode contributes no Maxwell
displacement; the vector couples to B through the original
Einstein-Maxwell inverse perturbation. -/
theorem density_components (a f s:ℂ) (e d:Fields) (i j:Fin 4):
    densityPert a f s e d i j=efDensityMatrix 0 (-d.L)
      (-a*e.B-s*e.L+f*d.L) i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [densityPert,inversePert,volumePert_zero,mm,barredEFInverse,metric,
      fieldPert,gaugePartial,gauge,wave,efFieldBackground,efDensityMatrix,Fin.sum_univ_four] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
