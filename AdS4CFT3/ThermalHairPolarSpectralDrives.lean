import AdS4CFT3.ThermalHairPolarSpectralSchurChart
import Mathlib.Analysis.Analytic.Linear

/-!
# The actual analytic three-source drive of the coupled longitudinal seed

In the regular metric chart the three equations are b=C′, the scalar
normal equation, and the shift normal equation. The last two loads
contain the true density-normal mixing and the scalar potential
Hessian, not independent analytic matrix entries. The column
decomposition below works in the entire Banach space of continuous
radial profiles, rather than after pointwise projection.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

structure MatterChart (X : Type*) [TopologicalSpace X] extends Chart X where
  radius : Path X
  mass : Path X
  metricMix : Path X

def effectiveMass (H : MatterChart X) (γ lam z : ℂ) :=
  H.lapse*(lift lam+H.radius^2*H.mass)+4*lift γ*H.radius^2*H.speed*H.profile^2-2*lift z*H.radius

abbrev Four (X : Type*) [TopologicalSpace X] := Fin 4→Path X
abbrev Three (X : Type*) [TopologicalSpace X] := Fin 3→Path X

def physicalLoads (H : MatterChart X) (γ lam z : ℂ) (q : Four X) : Three X :=
  let T:=metricSlot H.toChart γ lam z (q 0) (q 1) (q 2) (q 3)
  let B:=areaSlot H.toChart γ lam z (q 0) (q 1) (q 2) (q 3)
  ![B,effectiveMass H γ lam z*q 1-H.metricMix*T,-2*B-4*lift γ*H.profile*q 1]

def unitColumn (j : Fin 4) : Four X := Pi.single j 1
def geometricColumn (H : MatterChart X) (γ lam z : ℂ) (i : Fin 3) (j : Fin 4) :=
  physicalLoads H γ lam z (unitColumn j) i

/- The four columns multiply exactly the two slow variables C,v
and the regular fast variables Y,u. We do not divide by S. -/
set_option maxHeartbeats 1100000 in
theorem represented_by_columns (H : MatterChart X) (γ lam z : ℂ) (q : Four X) (i : Fin 3) :
    physicalLoads H γ lam z q i=
      geometricColumn H γ lam z i 0*q 0+geometricColumn H γ lam z i 1*q 1+
      geometricColumn H γ lam z i 2*q 2+geometricColumn H γ lam z i 3*q 3 := by
  ext x
  fin_cases i <;> simp [geometricColumn,physicalLoads,metricSlot,areaSlot,metricForce,areaForce,half,
    unitColumn,Pi.single_apply,ContinuousMap.smul_apply,smul_eq_mul] <;> ring

theorem load_analytic {H : MatterChart X} {γ lam z₀ : ℂ} (n : ∀x,schur H.toChart γ lam z₀ x≠0)
    {q : ℂ→Four X} (p : ∀j,AnalyticAt ℂ (fun z=>q z j) z₀) (i : Fin 3) :
    AnalyticAt ℂ (fun z=>physicalLoads H γ lam z (q z) i) z₀ := by
  have h:=physical_chart_spectral_analytic n (p 0) (p 1) (p 2) (p 3)
  have E:AnalyticAt ℂ (effectiveMass H γ lam) z₀:=by unfold effectiveMass;fun_prop
  fin_cases i
  · exact h.2
  · exact (E.mul (p 1)).sub (analyticAt_const.mul h.1)
  · exact (analyticAt_const.mul h.2).sub (analyticAt_const.mul (p 1))

theorem geometricColumn_analytic {H : MatterChart X} {γ lam z₀ : ℂ} (n : ∀x,schur H.toChart γ lam z₀ x≠0)
    (i : Fin 3) (j : Fin 4) : AnalyticAt ℂ (fun z=>geometricColumn H γ lam z i j) z₀ :=
  load_analytic (q:=fun _=>unitColumn j) n (fun _=>analyticAt_const) i

theorem normal_tip_suppression (H : MatterChart X) (γ lam z : ℂ) (x : X) (hh : H.speed x=0)
    (i : Fin 3) : geometricColumn H γ lam z i 2 x=0 ∧ geometricColumn H γ lam z i 3 x=0 := by
  fin_cases i <;> simp [geometricColumn,physicalLoads,metricSlot,areaSlot,metricForce,areaForce,half,
    unitColumn,Pi.single_apply,hh,ContinuousMap.smul_apply,smul_eq_mul]

#print axioms represented_by_columns
#print axioms geometricColumn_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
