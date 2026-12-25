import AdS4CFT3.GeometricCasimir
import AdS4CFT3.SphereRotation

/-! # Identification of the S² angular operators in the global AdS₄ modes
The Laplace–Beltrami operator in the stereographic metric and second
derivatives of the global rotation curves agree with opposite sign. -/
noncomputable section
namespace AdS4CFT3.GeometricTwoSphere
open FluxForms SphereChartGeneral CartesianHarmonics SphereRotation

def chart (y : Coord 2) : TwoSphere := ⟨position y, position_unit y⟩

theorem chart_rotation_agree (p : CPoly) (y : Coord 2) :
    lapC (m:=0) (fun z => restrictSphere p (chart z)) y =
    -angularOperator (restrictSphere p) (chart y) := by
  rw [sphere_rotation_casimir]
  exact laplace_eq_neg_casimir (m:=0) p y

/-- Each member of the already-constructed, independent 2ℓ+1-dimensional
signed-m multiplet obeys the genuine coordinate Laplace eigen-equation. -/
theorem chart_multiplet (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) (y : Coord 2) :
    let F := restrictSphere (cartesianHarmonic m l)
    lapC (m:=0) (fun z => F (chart z)) y = -(l:ℂ)*(l+1)*F (chart y) := by
  dsimp only
  rw [chart_rotation_agree, (sphere_eigenfunction l m hm).2]
  ring

end AdS4CFT3.GeometricTwoSphere
#print axioms AdS4CFT3.SphereChartGeneral.geometric_harmonic_eigen
#print axioms AdS4CFT3.GeometricTwoSphere.chart_multiplet
