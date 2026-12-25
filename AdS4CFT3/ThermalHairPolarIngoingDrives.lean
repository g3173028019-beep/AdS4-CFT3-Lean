import AdS4CFT3.ThermalHairPolarIngoingChartLimit

/-!
# Source matrix for the true coupled ingoing fixed point

The three fast unknowns are b=c′,u=v′,Y. After integrating the first two
from the two physical horizon values, all algebraic driving rows are the
sum of a linear form in (c,v) and S times a linear form in (Y,u). Both
coefficient arrays stay finite at the horizon. The third driving row uses
the freshly resolved b, not the free trial b; this preserves the small
factor in the shift equation for the full three-component map.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing

abbrev Triple := Fin 3→ℂ
abbrev Pair := Fin 2→ℂ

def scalarMass (r d s p U γ lam z : ℂ) := d*(lam+r^2*U)+4*γ*r^2*s*p^2-2*z*r

def slowDrive (r d s Z p V U mix γ lam z : ℂ) (a : Pair) : Triple :=
  let X:=solvedX r d s Z p V γ lam z (a 0) (a 1) 0 0
  let b:=solvedB r d s Z p V γ lam z (a 0) (a 1) 0 0
  ![b,scalarMass r d s p U γ lam z*a 1-mix*X,-2*b-4*γ*p*a 1]

def fastDrive (r d s Z p mix γ lam z : ℂ) (q : Pair) : Triple :=
  let x:=xFast r d s Z p γ lam z (q 0) (q 1)
  let b:=bFast r d s Z p γ lam z (q 0) (q 1)
  ![b,-mix*s*x,-2*b]

def physicalDrives (r d s Z p V U mix γ lam z c v Y u : ℂ) : Triple :=
  let X:=solvedX r d s Z p V γ lam z c v Y u
  let b:=solvedB r d s Z p V γ lam z c v Y u
  ![b,scalarMass r d s p U γ lam z*v-mix*X,-2*b-4*γ*p*v]

theorem separated_drives (r d s Z p V U mix γ lam z c v Y u : ℂ) :
    physicalDrives r d s Z p V U mix γ lam z c v Y u=
      slowDrive r d s Z p V U mix γ lam z ![c,v]+s • fastDrive r d s Z p mix γ lam z ![Y,u] := by
  obtain ⟨h,b⟩:=fast_inputs_are_suppressed r d s Z p V γ lam z c v Y u
  funext i;fin_cases i <;> dsimp [physicalDrives,slowDrive,fastDrive] <;> simp only [b,h] <;> ring

def slowCoeffs (r d s Z p V U mix γ lam z : ℂ) (i : Fin 3) (j : Fin 2) :=
  slowDrive r d s Z p V U mix γ lam z (Pi.single j 1) i
def fastCoeffs (r d s Z p mix γ lam z : ℂ) (i : Fin 3) (j : Fin 2) :=
  fastDrive r d s Z p mix γ lam z (Pi.single j 1) i

theorem separated_columns (r d s Z p V U mix γ lam z c v Y u : ℂ) (i : Fin 3) :
    physicalDrives r d s Z p V U mix γ lam z c v Y u i=
      slowCoeffs r d s Z p V U mix γ lam z i 0*c+slowCoeffs r d s Z p V U mix γ lam z i 1*v+
      s*(fastCoeffs r d s Z p mix γ lam z i 0*Y+fastCoeffs r d s Z p mix γ lam z i 1*u) := by
  rw [separated_drives]
  fin_cases i <;> simp [slowCoeffs,fastCoeffs,slowDrive,fastDrive,solvedX,solvedB,xDrive,bDrive,xFast,bFast,
    Pi.single_apply] <;> ring

/-- In the regular case this packages the *original* inward scalar and shift
transport rows. No angular or scalar test-particle decoupling is invoked. -/
theorem horizon_drives {R d k p V U mix γ lam z : ℂ} (c v Y u : ℂ) :
    physicalDrives R d 0 k p V U mix γ lam z c v Y u=
      slowDrive R d 0 k p V U mix γ lam z ![c,v] := by simp [separated_drives]

#print axioms separated_columns
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
