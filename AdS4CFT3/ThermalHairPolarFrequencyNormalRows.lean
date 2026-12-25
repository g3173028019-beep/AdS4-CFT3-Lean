import AdS4CFT3.ThermalHairPolarFrozenNormalInverse
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Local analytic continuation of the actual horizon normal rows

All normal paths live on the same closed radial slab. A regular inverse
is required at just the center frequency. The shifted inverse solves the
true differential equation, with the true shifted indicial boundary
row, for nearby (possibly complex) z. No regularity of exp(zτ) as a
sup-norm path on the oscillatory horizon has been assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology ContDiff

abbrev SlabPath (R b : ℝ) := C(Icc R b,ℂ)

def radiusValue {R b : ℝ} (t : ℝ) (e : t∈Icc R b) (u : SlabPath R b) := u ⟨t,e⟩
def extendPath {R b : ℝ} (rb : R≤b) (u : SlabPath R b) (r : ℝ) := u (projIcc R b rb r)

/-- Relative frequency coefficient N multiplies u without a radial
derivative. The principal need not be positive at the left endpoint. -/
structure NormalData (R b : ℝ) where
  interval : R<b
  principal : ℝ→ℂ
  drift : ℝ→ℂ
  weight : SlabPath R b
  indicial : ℂ

def multiplyPath {R b : ℝ} (m : SlabPath R b) : Op (SlabPath R b) := ContinuousLinearMap.mul ℂ _ m

structure RegularRow {R b : ℝ} (N : NormalData R b) (z : ℂ) (f u : SlabPath R b) : Prop where
  endpoint : let x : Icc R b:=⟨R,⟨le_rfl,N.interval.le⟩⟩
             (N.indicial+z*N.weight x)*u x=f x
  exterior : ∀ r : ℝ,∀er : r∈Ioo R b,
    let x : Icc R b:=⟨r,Ioo_subset_Icc_self er⟩
    ∃ j : ℂ,HasDerivAt (extendPath N.interval.le u) j r ∧
      N.principal r*j+(N.drift r+z*N.weight x)*u x=f x

theorem normal_rebase_iff {R b : ℝ} (N : NormalData R b) (z₀ z : ℂ) (f u : SlabPath R b) :
    RegularRow N z f u ↔ RegularRow N z₀ (f-(z-z₀) • (multiplyPath N.weight u)) u := by
  constructor
  · intro q
    constructor
    · have h:=q.endpoint
      change _=f _-(z-z₀)*(N.weight _*u _)
      rw [←h];ring
    · intro r er
      obtain ⟨j,d,e⟩:=q.exterior r er
      refine ⟨j,d,?_⟩
      change _=f _-(z-z₀)*(N.weight _*u _)
      rw [←e];ring
  · intro q
    constructor
    · have h:=q.endpoint
      change _=f _-(z-z₀)*(N.weight _*u _) at h
      linear_combination (norm:=ring) h
    · intro r er
      obtain ⟨j,d,e⟩:=q.exterior r er
      refine ⟨j,d,?_⟩
      change _=f _-(z-z₀)*(N.weight _*u _) at e
      linear_combination (norm:=ring) e

def Represents {R b : ℝ} (N : NormalData R b) (z : ℂ) (A : Op (SlabPath R b)) :=
  ∀ f u : SlabPath R b,RegularRow N z f u ↔ u=A f

theorem represents_transfer {R b : ℝ} {N : NormalData R b} {z₀ z : ℂ} {A : Op (SlabPath R b)}
    (rep : Represents N z₀ A) (n : IsUnit (frozen A (multiplyPath N.weight) z₀ z)) :
    Represents N z (transfer A (multiplyPath N.weight) z₀ z) := by
  intro f u
  rw [normal_rebase_iff N z₀ z,rep]
  constructor
  · exact frozen_unique n
  · rintro rfl;exact frozen_equation n f

theorem holomorphic_slab_normal {R b : ℝ} {N : NormalData R b} {z₀ : ℂ} {A : Op (SlabPath R b)}
    (rep : Represents N z₀ A) {f : ℂ→SlabPath R b} (hf : AnalyticAt ℂ f z₀) :
    ∃ u : ℂ→SlabPath R b,AnalyticAt ℂ u z₀ ∧
      ∀ᶠ z in 𝓝 z₀,RegularRow N z (f z) (u z) ∧ ∀ v,RegularRow N z (f z) v → v=u z := by
  refine ⟨fun z=>transfer A (multiplyPath N.weight) z₀ z (f z),analytic_regular_normal hf,?_⟩
  filter_upwards [frozen_unit_near A (multiplyPath N.weight) z₀] with z nz
  have a:=represents_transfer rep nz
  exact ⟨(a _ _).mpr rfl,fun v h=>(a _ v).mp h⟩

def scalarWeightPath (R b : ℝ) : SlabPath R b :=
  ⟨fun x=>2*(x.val:ℂ)^2,by fun_prop⟩

/-- Actual KG normal principal r²S, geometric drift 2rS+r² S′,
frequency coefficient 2r², scalar horizon row R²(k+2z)u_H=f_H. -/
def scalarNormal {R b : ℝ} (rb : R<b) (s : ℝ→ℝ) (k : ℝ) : NormalData R b where
  interval:=rb
  principal:=fun r=>(r:ℂ)^2*(s r:ℂ)
  drift:=fun r=>2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)
  weight:=scalarWeightPath R b
  indicial:=(R:ℂ)^2*k

/-- Actual metric shift principal S, drift 2S′+S D′/D,
frequency coefficient 2 and horizon row 2(k+z)Y_H=f_H. -/
def shiftNormal {R b : ℝ} (rb : R<b) (d s : ℝ→ℝ) (k : ℝ) : NormalData R b where
  interval:=rb
  principal:=fun r=>(s r:ℂ)
  drift:=fun r=>2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)
  weight:=ContinuousMap.const _ 2
  indicial:=2*(k:ℂ)

theorem scalar_indicial_value {R b : ℝ} {rb : R<b} {s : ℝ→ℝ} {k : ℝ} {z : ℂ} {f u : SlabPath R b}
    (eq : RegularRow (scalarNormal rb s k) z f u) :
    let x : Icc R b:=⟨R,⟨le_rfl,rb.le⟩⟩
    (R:ℂ)^2*((k:ℂ)+2*z)*u x=f x := by
  have a:=eq.endpoint
  dsimp [scalarNormal,scalarWeightPath] at a ⊢;linear_combination (norm:=ring) a

theorem shift_indicial_value {R b : ℝ} {rb : R<b} {d s : ℝ→ℝ} {k : ℝ} {z : ℂ} {f Y : SlabPath R b}
    (eq : RegularRow (shiftNormal rb d s k) z f Y) :
    let x : Icc R b:=⟨R,⟨le_rfl,rb.le⟩⟩
    2*((k:ℂ)+z)*Y x=f x := by
  have a:=eq.endpoint
  dsimp [shiftNormal] at a ⊢;linear_combination (norm:=ring) a

#print axioms holomorphic_slab_normal
#print axioms normal_rebase_iff
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
