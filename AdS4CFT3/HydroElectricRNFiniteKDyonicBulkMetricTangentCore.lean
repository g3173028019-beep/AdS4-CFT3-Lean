import AdS4CFT3.PlanarDyonicDuality
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellDensity
/-!
# General planar EF inverse and Maxwell density tangent

A boundary duality chart alone does not prove the actual
magnetic bulk perturbation. For the same regular barred EF
metric, retain an arbitrary symmetric metric variation (all
ten entries) and arbitrary six entries of δF. The true density
variation contains both inverse-inverse terms and the volume
term. At electric/magnetic background charge (q,b) these
metric contributions have explicit six-slot expressions.
The Hodge-compatible tangent rotates the true density and
true two-form simultaneously, also at f=0.
-/
noncomputable section
set_option maxHeartbeats 600000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat

structure EFMetricTangent where
  vv:ℂ
  vu:ℂ
  vx:ℂ
  vy:ℂ
  uu:ℂ
  ux:ℂ
  uy:ℂ
  xx:ℂ
  xy:ℂ
  yy:ℂ

def EFMetricTangent.entry (h:EFMetricTangent) (i j:Fin 4):ℂ:=
  if i=0 then (if j=0 then h.vv else if j=1 then h.vu else if j=2 then h.vx else h.vy)
  else if i=1 then (if j=0 then h.vu else if j=1 then h.uu else if j=2 then h.ux else h.uy)
  else if i=2 then (if j=0 then h.vx else if j=1 then h.ux else if j=2 then h.xx else h.xy)
  else (if j=0 then h.vy else if j=1 then h.uy else if j=2 then h.xy else h.yy)

lemma tangent_symmetric (h:EFMetricTangent) (i j:Fin 4):h.entry i j=h.entry j i:=by
  fin_cases i <;> fin_cases j <;> simp [EFMetricTangent.entry]

def tangentInverse (f:ℂ) (h:EFMetricTangent) (i j:Fin 4):ℂ:=
  -efMatMul (efMatMul (barredEFInverse f) h.entry) (barredEFInverse f) i j

def tangentVolume (f:ℂ) (h:EFMetricTangent):ℂ:=
  (∑i:Fin 4,efMatMul (barredEFInverse f) h.entry i i)/2

lemma tangent_volume_exact (f:ℂ) (h:EFMetricTangent):
    tangentVolume f h= -h.vu+f*h.uu/2+(h.xx+h.yy)/2:=by
  simp [tangentVolume,efMatMul,barredEFInverse,EFMetricTangent.entry,Fin.sum_univ_four]
  ring

def chargeTwo (q b:ℂ):Two:=⟨q,0,0,b,0,0⟩


def tangentInverseComponents (f:ℂ) (h:EFMetricTangent):EFMetricTangent:=
  ⟨-h.uu,-h.vu+f*h.uu,h.ux,h.uy,-h.vv+2*f*h.vu-f^2*h.uu,
    h.vx-f*h.ux,h.vy-f*h.uy,-h.xx,-h.xy,-h.yy⟩

lemma tangent_inverse_exact (f:ℂ) (h:EFMetricTangent) (i j:Fin 4):
    tangentInverse f h i j=(tangentInverseComponents f h).entry i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [tangentInverse,tangentInverseComponents,efMatMul,barredEFInverse,
      EFMetricTangent.entry,Fin.sum_univ_four] <;>ring

def densityMetricSlot (f:ℂ) (h:EFMetricTangent) (P:Two) (i j:Fin 4):ℂ:=
  let W:=barredEFInverse f
  let U:=tangentInverse f h
  efMatMul (efMatMul U (AdS4CFT3.Planar.Dyon.entry P)) W i j+
  efMatMul (efMatMul W (AdS4CFT3.Planar.Dyon.entry P)) U i j+
  tangentVolume f h*efMatMul (efMatMul W (AdS4CFT3.Planar.Dyon.entry P)) W i j

def densityMetricTwo (f:ℂ) (h:EFMetricTangent) (P:Two):Two:=
  ⟨densityMetricSlot f h P 0 1,densityMetricSlot f h P 0 2,
    densityMetricSlot f h P 0 3,densityMetricSlot f h P 2 3,
    densityMetricSlot f h P 3 1,densityMetricSlot f h P 1 2⟩

def chargeMetricFactor (f:ℂ) (h:EFMetricTangent):ℂ:=
  -h.vu+f*h.uu/2-(h.xx+h.yy)/2

def electricMetricDensity (f q:ℂ) (h:EFMetricTangent):Two:=
  ⟨q*chargeMetricFactor f h,q*h.ux,q*h.uy,0,q*h.vy,-q*h.vx⟩

def magneticMetricDensity (f b:ℂ) (h:EFMetricTangent):Two:=
  ⟨0,-b*h.uy,b*h.ux,b*chargeMetricFactor f h,-b*(h.vx-f*h.ux),-b*(h.vy-f*h.uy)⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
