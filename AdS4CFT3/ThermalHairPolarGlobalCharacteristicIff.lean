import AdS4CFT3.ThermalHairPolarCanonicalHorizonSuperposition
import AdS4CFT3.ThermalHairPolarPhysicalSingularSpectrum

/-!
# Exact source determinant criterion for all admitted Einstein–KG eigenmodes

An arbitrary regular homogeneous exterior mode, not necessarily presented
as one of the two constructed columns, has the same five readings as the
canonical mode at its own two horizon amplitudes. Conversely a null
vector of the characteristic matrix gives a genuine admitted solution.
Thus each of the canonical determinants detects exactly the regular
ingoing eigenfrequencies of its own boundary condition. This criterion
is not asserted for weaker/distributional horizon classes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

def spectralRows (μ : ℝ) (κ : Option ℝ) (q : Cell) : ℂ :=
  match κ with
  | none=>q 3
  | some h=>(h:ℂ)*q 3-(q 4+(Real.log μ:ℂ)*q 3)

theorem rows_superpose (μ : ℝ) (κ : Option ℝ) (c v : ℂ) (q p : Cell) :
    spectralRows μ κ (combo c v q p)=c*spectralRows μ κ q+v*spectralRows μ κ p :=by
  cases κ <;> dsimp [spectralRows,combo] <;> ring

theorem source_kernel_iff {M N A B : ℂ} :
    M*B-N*A=0 ↔ ∃c v : ℂ,(c≠0 ∨ v≠0) ∧ drive M N c v=0 ∧ drive A B c v=0 :=by
  refine ⟨homogeneous_horizon,?_⟩
  rintro ⟨c,v,n,p,q⟩
  dsimp [drive] at p q
  rcases n with h|h
  · exact (mul_eq_zero.mp (show (M*B-N*A)*c=0 by linear_combination B*p-N*q)).resolve_right h
  · exact (mul_eq_zero.mp (show (M*B-N*A)*v=0 by linear_combination M*q-A*p)).resolve_right h

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def admittedMode (lam μ : ℝ) (κ : Option ℝ) (z : ℂ) :=
  ∃C V : ℂ,∃q : Cell,(C≠0 ∨ V≠0) ∧ H.PhysicalReadings lam z C V q ∧ q 0=0 ∧ spectralRows μ κ q=0

theorem characteristic_nullspace_iff (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (μ : ℝ) (κ : Option ℝ) {z : ℂ} (hz : 0<z.re) :
    let u:=H.globalReadings lam 1 0 z;let p:=H.globalReadings lam 0 1 z
    u 0*spectralRows μ κ p-p 0*spectralRows μ κ u=0 ↔ H.admittedMode lam μ κ z :=by
  let u:=H.globalReadings lam 1 0 z;let p:=H.globalReadings lam 0 1 z
  have eq (c v : ℂ) := H.canonical_two_column_formula F gp lp hz c v
  change u 0*spectralRows μ κ p-p 0*spectralRows μ κ u=0 ↔ _
  rw [source_kernel_iff]
  constructor
  · rintro ⟨c,v,n,a,b⟩
    have E:=(H.global_incoming_holomorphic F gp lp c v).2 z hz
    rw [eq] at E
    refine ⟨c,v,_,n,E,?_,?_⟩
    · dsimp [combo];simpa [drive,mul_comm] using a
    · rw [rows_superpose];simpa [drive,mul_comm] using b
  · rintro ⟨c,v,q,n,E,a,b⟩
    have eq':q=combo c v u p:=(H.unique_boundary_readings lp hz.le E (H.own_readings ⟨_,E⟩)).trans (eq c v)
    rw [eq'] at a b;rw [rows_superpose] at b
    exact ⟨c,v,n,by simpa [drive,combo,mul_comm] using a,by simpa [drive,mul_comm] using b⟩

theorem all_admitted_source_zeros (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (μ κ : ℝ) {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ((fixedMatrix U V).det z=0 ↔ H.admittedMode lam μ none z) ∧
    ((mixedMatrix U V κ μ).det z=0 ↔ H.admittedMode lam μ (some κ) z) :=
  ⟨H.characteristic_nullspace_iff F gp lp μ none hz,H.characteristic_nullspace_iff F gp lp μ (some κ) hz⟩

end StationaryHair
#print axioms StationaryHair.all_admitted_source_zeros
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
