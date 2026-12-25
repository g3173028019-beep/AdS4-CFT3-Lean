import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-!
# Physical energy versus momentum in a time-dependent metric source

The boundary stress is symmetric before lowering an index.
At background ε,p,p, raising/lowering in the actual
homogeneous Lorentzian metric with time-space shift B_i
gives δT^t_i=δT^{ti}+ε B_i and −δT^i_t=δT^{ti}−p B_i.
Thus the energy-current contact is precisely −(ε+p)B_i.
This is the coordinate Ward normalization needed by
the thermal AC graph; omitting it leaves a false 1/s pole.
-/
noncomputable section
open Matrix Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

abbrev BoundaryIndex:=Fin 3
abbrev BoundaryTensor:=Matrix BoundaryIndex BoundaryIndex ℂ

def minkowski:BoundaryTensor:=!![-1,0,0;0,1,0;0,0,1]
def metricTangent (Bx By:ℂ):BoundaryTensor:=!![0,Bx,By;Bx,0,0;By,0,0]
def stressBackground (ε p:ℂ):BoundaryTensor:=!![ε,0,0;0,p,0;0,0,p]
def stressVectorTangent (X Y:ℂ):BoundaryTensor:=!![0,X,Y;X,0,0;Y,0,0]
def mixedStressVariation (ε p Bx By X Y:ℂ):BoundaryTensor:=
  stressVectorTangent X Y*minkowski+stressBackground ε p*metricTangent Bx By

theorem mixed_momentum_contact (ε p Bx By X Y:ℂ):
    mixedStressVariation ε p Bx By X Y 0 1=X+ε*Bx∧
    mixedStressVariation ε p Bx By X Y 0 2=Y+ε*By:=by
  constructor <;>norm_num [mixedStressVariation,stressVectorTangent,minkowski,stressBackground,
    metricTangent,Matrix.mul_apply,Fin.sum_univ_three]

theorem mixed_energy_contact (ε p Bx By X Y:ℂ):
    -(mixedStressVariation ε p Bx By X Y 1 0)=
      mixedStressVariation ε p Bx By X Y 0 1-(ε+p)*Bx∧
    -(mixedStressVariation ε p Bx By X Y 2 0)=
      mixedStressVariation ε p Bx By X Y 0 2-(ε+p)*By:=by
  constructor <;>norm_num [mixedStressVariation,stressVectorTangent,minkowski,stressBackground,
    metricTangent,Matrix.mul_apply,Fin.sum_univ_three] <;>ring

theorem chemical_heat_current (ε p μ Bx By X Y Jx Jy:ℂ):
    -(mixedStressVariation ε p Bx By X Y 1 0)-μ*Jx=
      mixedStressVariation ε p Bx By X Y 0 1-(ε+p)*Bx-μ*Jx∧
    -(mixedStressVariation ε p Bx By X Y 2 0)-μ*Jy=
      mixedStressVariation ε p Bx By X Y 0 2-(ε+p)*By-μ*Jy:=by
  rw [(mixed_energy_contact ε p Bx By X Y).1,(mixed_energy_contact ε p Bx By X Y).2]
  exact ⟨rfl,rfl⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
