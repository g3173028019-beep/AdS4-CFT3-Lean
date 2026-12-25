import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lorentzian AdS₄ and the projectivized null cone

Metric signature `(-,-,+,+,+)` in the ambient space; the Minkowski section
has signature `(-,+,+)`. This file gives an algebraic realization of the
bulk quadric, its Poincaré chart, and boundary conformal transformations. It
does not identify the universal cover with the projective compactification.
-/

noncomputable section

namespace AdS4CFT3.Geometry

abbrev Ambient := Fin 5 → ℝ
abbrev Mink := Fin 3 → ℝ

/-- Ambient form with time coordinates 0 and 1. -/
def B (X Y : Ambient) : ℝ :=
  -(X 0 * Y 0) - X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 + X 4 * Y 4

/-- Lorentzian metric on the three-dimensional Minkowski section. -/
def eta (p q : Mink) : ℝ := -(p 0 * q 0) + p 1 * q 1 + p 2 * q 2

def gauge (X : Ambient) : ℝ := X 0 + X 4
def middle (X : Ambient) : Mink := ![X 1, X 2, X 3]

theorem B_symmetric (X Y : Ambient) : B X Y = B Y X := by unfold B; ring
theorem eta_symmetric (p q : Mink) : eta p q = eta q p := by unfold eta; ring

theorem B_smul (s t : ℝ) (X Y : Ambient) :
    B (s • X) (t • Y) = s * t * B X Y := by simp [B]; ring

theorem gauge_smul (s : ℝ) (X : Ambient) : gauge (s • X) = s * gauge X := by
  simp [gauge]; ring

/-- A polynomial lift. At z = 0 this is the normalized null-cone section.
For z ≠ 0 multiplication by R/z gives the bulk Poincaré point. -/
def compact (z : ℝ) (p : Mink) : Ambient :=
  ![(1 + z ^ 2 + eta p p) / 2, p 0, p 1, p 2, (1 - z ^ 2 - eta p p) / 2]

def boundaryLift (p : Mink) : Ambient := compact 0 p

/-- Unit-light-cone-gauge compact representative; in particular nonzero. -/
theorem gauge_compact (z : ℝ) (p : Mink) : gauge (compact z p) = 1 := by
  simp [gauge, compact]; ring

theorem middle_compact (z : ℝ) (p : Mink) : middle (compact z p) = p := by
  ext i; fin_cases i <;> simp [middle, compact]

theorem B_compact (z w : ℝ) (p q : Mink) :
    B (compact z p) (compact w q) = -(z ^ 2 + w ^ 2 + eta (p - q) (p - q)) / 2 := by
  simp [B, compact, eta]; ring

theorem B_compact_self (z : ℝ) (p : Mink) : B (compact z p) (compact z p) = -z ^ 2 := by
  rw [B_compact]; simp [eta]

theorem boundary_interval (p q : Mink) :
    B (boundaryLift p) (boundaryLift q) = -eta (p - q) (p - q) / 2 := by
  simpa [boundaryLift] using B_compact 0 0 p q

theorem boundary_null (p : Mink) : B (boundaryLift p) (boundaryLift p) = 0 := by
  simpa [boundaryLift] using B_compact_self 0 p

theorem boundary_nonzero (p : Mink) : boundaryLift p ≠ 0 := by
  intro h
  have h' : gauge (boundaryLift p) = 1 := gauge_compact 0 p
  rw [h] at h'
  norm_num [gauge] at h'

/-- Hyperboloid model; take R > 0 for physical radius. -/
def Quadric (R : ℝ) := {X : Ambient // B X X = -R ^ 2}

def bulk (R z : ℝ) (p : Mink) : Ambient := (R / z) • compact z p

theorem bulk_on_quadric (R z : ℝ) (hz : z ≠ 0) (p : Mink) :
    B (bulk R z p) (bulk R z p) = -R ^ 2 := by
  rw [bulk, B_smul, B_compact_self]; field_simp

/-- A point of the positive-z Lorentzian Poincaré patch. -/
def patchPoint (R z : ℝ) (hz : 0 < z) (p : Mink) : Quadric R :=
  ⟨bulk R z p, bulk_on_quadric R z hz.ne' p⟩

theorem bulk_chordal (R z w : ℝ) (hz : z ≠ 0) (hw : w ≠ 0) (p q : Mink) :
    B (bulk R z p) (bulk R w q) =
      -(R ^ 2 * (z ^ 2 + w ^ 2 + eta (p - q) (p - q))) / (2 * z * w) := by
  rw [bulk, bulk, B_smul, B_compact]; field_simp

theorem bulk_boundary_pairing (R z : ℝ) (hz : z ≠ 0) (p q : Mink) :
    B (bulk R z p) (boundaryLift q) =
      -(R * (z ^ 2 + eta (p - q) (p - q))) / (2 * z) := by
  have h := B_smul (R / z) 1 (compact z p) (compact 0 q)
  rw [one_smul, B_compact] at h
  unfold bulk boundaryLift
  rw [h]; field_simp; ring

/-- Multiplication by z/R removes the divergent bulk representative exactly. -/
theorem compactification (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (p : Mink) :
    (z / R) • bulk R z p = compact z p := by
  rw [bulk, smul_smul]
  have h : z / R * (R / z) = 1 := by field_simp
  rw [h, one_smul]

/-- Null nonzero ambient representatives, not quotiented by time lifts. -/
def NullRep := {X : Ambient // B X X = 0 ∧ X ≠ 0}

def boundaryRep (p : Mink) : NullRep :=
  ⟨boundaryLift p, boundary_null p, boundary_nonzero p⟩

/-- Projectivization by all nonzero real scalars (includes the antipode). -/
def raySetoid : Setoid NullRep where
  r X Y := ∃ a : ℝ, a ≠ 0 ∧ Y.val = a • X.val
  iseqv := {
    refl := by intro X; exact ⟨1, one_ne_zero, (one_smul ℝ X.val).symm⟩
    symm := by
      rintro X Y ⟨a, ha, h⟩
      refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    trans := by
      rintro X Y Z ⟨a, ha, h⟩ ⟨b, hb, k⟩
      exact ⟨b * a, mul_ne_zero hb ha, by rw [k, h, smul_smul]⟩ }

def ProjectiveBoundary := Quotient raySetoid

def boundaryClass (p : Mink) : ProjectiveBoundary := Quotient.mk raySetoid (boundaryRep p)

theorem boundaryClass_injective : Function.Injective boundaryClass := by
  intro p q h
  obtain ⟨a, _, ha⟩ := Quotient.exact h
  change boundaryLift q = a • boundaryLift p at ha
  have hs := congrArg gauge ha
  rw [gauge_smul] at hs
  change gauge (compact 0 q) = a * gauge (compact 0 p) at hs
  rw [gauge_compact, gauge_compact, mul_one] at hs
  rw [← hs, one_smul] at ha
  simpa [boundaryLift, middle_compact] using (congrArg middle ha).symm

/-- On the section gauge = 1 the null-cone coordinates are unique. -/
theorem normalized_null_reconstruct (X : Ambient) (hQ : B X X = 0) (hs : gauge X = 1) :
    boundaryLift (middle X) = X := by
  have hη : eta (middle X) (middle X) = X 0 - X 4 := by
    calc
      eta (middle X) (middle X) = (X 0 - X 4) * (X 0 + X 4) := by
        simp [B] at hQ
        simp [eta, middle]
        nlinarith
      _ = X 0 - X 4 := by change (X 0 - X 4) * gauge X = _; rw [hs, mul_one]
  unfold middle at hη
  ext i
  fin_cases i <;> simp [boundaryLift, compact, middle, hη] <;> unfold gauge at hs <;> linarith

/-- Read Minkowski coordinates of a chart-admissible representative. -/
def chart (X : Ambient) : Mink := middle ((gauge X)⁻¹ • X)

theorem chart_null_reconstruct (X : Ambient) (hQ : B X X = 0) (hs : gauge X ≠ 0) :
    gauge X • boundaryLift (chart X) = X := by
  have hQ' : B ((gauge X)⁻¹ • X) ((gauge X)⁻¹ • X) = 0 := by
    rw [B_smul, hQ, mul_zero]
  have hs' : gauge ((gauge X)⁻¹ • X) = 1 := by
    rw [gauge_smul, inv_mul_cancel₀ hs]
  unfold chart
  rw [normalized_null_reconstruct _ hQ' hs', smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Definition of the ambient orthogonal linear group; restricting determinant
to one gives SO(2,3), with no need to assume time-orientation preservation. -/
def IsO23 (g : Ambient ≃ₗ[ℝ] Ambient) : Prop := ∀ X Y, B (g X) (g Y) = B X Y
def IsSO23 (g : Ambient ≃ₗ[ℝ] Ambient) : Prop := IsO23 g ∧ LinearMap.det g.toLinearMap = 1

theorem isO23_symm {g : Ambient ≃ₗ[ℝ] Ambient} (hg : IsO23 g) : IsO23 g.symm := by
  intro X Y
  simpa using (hg (g.symm X) (g.symm Y)).symm

def onQuadric (g : Ambient ≃ₗ[ℝ] Ambient) (hg : IsO23 g) (R : ℝ) : Quadric R ≃ Quadric R where
  toFun X := ⟨g X.val, (hg _ _).trans X.property⟩
  invFun X := ⟨g.symm X.val, (isO23_symm hg _ _).trans X.property⟩
  left_inv X := Subtype.ext (g.symm_apply_apply X.val)
  right_inv X := Subtype.ext (g.apply_symm_apply X.val)

def onNullRep (g : Ambient ≃ₗ[ℝ] Ambient) (hg : IsO23 g) (X : NullRep) : NullRep :=
  ⟨g X.val, (hg _ _).trans X.property.1, by simpa using X.property.2⟩

def onBoundary (g : Ambient ≃ₗ[ℝ] Ambient) (hg : IsO23 g) : ProjectiveBoundary → ProjectiveBoundary :=
  Quotient.map (onNullRep g hg) (by
    rintro X Y ⟨a, ha, h⟩
    exact ⟨a, ha, by change g Y.val = a • g X.val; rw [h, map_smul]⟩)

/-- Light-cone projective normalization factor on a Minkowski chart. -/
def sigma (g : Ambient ≃ₗ[ℝ] Ambient) (p : Mink) : ℝ := gauge (g (boundaryLift p))

def chartAction (g : Ambient ≃ₗ[ℝ] Ambient) (p : Mink) : Mink := chart (g (boundaryLift p))

theorem chartAction_rep (g : Ambient ≃ₗ[ℝ] Ambient) (hg : IsO23 g) (p : Mink)
    (hp : sigma g p ≠ 0) :
    sigma g p • boundaryLift (chartAction g p) = g (boundaryLift p) :=
  chart_null_reconstruct _ ((hg _ _).trans (boundary_null p)) hp

/-- Exact conformal transformation of a finite squared interval wherever the
two transformed points remain in the chart; in particular null separation is
preserved. This is derived from the cone, not posited as covariance. -/
theorem conformal_interval (g : Ambient ≃ₗ[ℝ] Ambient) (hg : IsO23 g) (p q : Mink)
    (hp : sigma g p ≠ 0) (hq : sigma g q ≠ 0) :
    eta (chartAction g p - chartAction g q) (chartAction g p - chartAction g q) =
      eta (p - q) (p - q) / (sigma g p * sigma g q) := by
  have h := hg (boundaryLift p) (boundaryLift q)
  rw [← chartAction_rep g hg p hp, ← chartAction_rep g hg q hq, B_smul,
    boundary_interval, boundary_interval] at h
  apply (eq_div_iff (mul_ne_zero hp hq)).2
  nlinarith only [h]


/-- A normalized representative of the quadric is uniquely recovered by
its radial coordinate z and its three Minkowski coordinates. -/
theorem normalized_compact_reconstruct (X : Ambient) (z : ℝ)
    (hQ : B X X = -z ^ 2) (hs : gauge X = 1) :
    compact z (middle X) = X := by
  have hη : eta (middle X) (middle X) = X 0 - X 4 - z ^ 2 := by
    calc
      eta (middle X) (middle X) = (X 0 - X 4) * (X 0 + X 4) - z ^ 2 := by
        simp [B] at hQ
        simp [eta, middle]
        nlinarith
      _ = _ := by change (X 0 - X 4) * gauge X - z ^ 2 = _; rw [hs, mul_one]
  unfold middle at hη
  ext i
  fin_cases i <;> simp [compact, middle, hη] <;> unfold gauge at hs <;> linarith

theorem gauge_bulk (R z : ℝ) (p : Mink) : gauge (bulk R z p) = R / z := by
  rw [bulk, gauge_smul, gauge_compact, mul_one]

theorem recover_chart_bulk (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (p : Mink) :
    chart (bulk R z p) = p := by
  rw [chart, gauge_bulk, bulk, smul_smul, inv_mul_cancel₀ (div_ne_zero hR hz), one_smul,
    middle_compact]

theorem reconstruct_bulk (R : ℝ) (hR : R ≠ 0) (X : Quadric R) (hs : gauge X.val ≠ 0) :
    bulk R (R / gauge X.val) (chart X.val) = X.val := by
  have hQ' : B ((gauge X.val)⁻¹ • X.val) ((gauge X.val)⁻¹ • X.val) =
      -(R / gauge X.val) ^ 2 := by
    rw [B_smul, X.property]; field_simp
  have hs' : gauge ((gauge X.val)⁻¹ • X.val) = 1 := by
    rw [gauge_smul, inv_mul_cancel₀ hs]
  unfold bulk chart
  rw [normalized_compact_reconstruct _ _ hQ' hs', smul_smul]
  have h : R / (R / gauge X.val) * (gauge X.val)⁻¹ = 1 := by field_simp
  rw [h, one_smul]

/-- The positive Poincaré chart is onto *exactly* the positive-gauge patch;
no surjectivity onto the global quadric is asserted. -/
def patchEquiv (R : ℝ) (hR : 0 < R) :
    ({z : ℝ // 0 < z} × Mink) ≃ {X : Quadric R // 0 < gauge X.val} where
  toFun a := ⟨patchPoint R a.1.val a.1.property a.2, by
    change 0 < gauge (bulk R a.1.val a.2); rw [gauge_bulk]
    exact div_pos hR a.1.property⟩
  invFun X := (⟨R / gauge X.val.val, div_pos hR X.property⟩, chart X.val.val)
  left_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      change R / gauge (bulk R a.1.val a.2) = a.1.val
      rw [gauge_bulk]; field_simp
    · exact recover_chart_bulk R a.1.val hR.ne' a.1.property.ne' a.2
  right_inv X := Subtype.ext (Subtype.ext (reconstruct_bulk R hR.ne' X.val X.property.ne'))

/-- Coefficient of the linear term of the compact lift along (dz, v). -/
def compactVelocity (z : ℝ) (p : Mink) (dz : ℝ) (v : Mink) : Ambient :=
  ![z * dz + eta p v, v 0, v 1, v 2, -(z * dz + eta p v)]

/-- Coefficient of the quadratic term along (dz,v). -/
def compactAccelerationCoeff (dz : ℝ) (v : Mink) : Ambient :=
  ![(dz ^ 2 + eta v v) / 2, 0, 0, 0, -(dz ^ 2 + eta v v) / 2]

theorem compact_along_line (z : ℝ) (p : Mink) (dz : ℝ) (v : Mink) (t : ℝ) :
    compact (z + t * dz) (p + t • v) =
      compact z p + t • compactVelocity z p dz v + (t ^ 2) • compactAccelerationCoeff dz v := by
  ext i
  fin_cases i <;> simp [compact, compactVelocity, compactAccelerationCoeff, eta] <;> ring

/-- Derivative of the unnormalized Poincaré embedding along (dz,v). -/
def bulkVelocity (R z : ℝ) (p : Mink) (dz : ℝ) (v : Mink) : Ambient :=
  (R / z) • compactVelocity z p dz v - (R * dz / z ^ 2) • compact z p

/-- Orthogonality to the normal of the quadric. -/
theorem tangent_to_quadric (R z : ℝ) (hz : z ≠ 0) (p : Mink) (a : ℝ) (v : Mink) :
    B (bulk R z p) (bulkVelocity R z p a v) = 0 := by
  simp [B, bulk, bulkVelocity, compact, compactVelocity, eta]
  field_simp; ring

/-- Lorentzian Poincaré metric, not the Euclidean hyperbolic-space metric. -/
theorem patch_metric (R z : ℝ) (hz : z ≠ 0) (p : Mink) (a b : ℝ) (v w : Mink) :
    B (bulkVelocity R z p a v) (bulkVelocity R z p b w) =
      (R ^ 2 / z ^ 2) * (a * b + eta v w) := by
  simp [B, bulkVelocity, compact, compactVelocity, eta]
  field_simp; ring


theorem compact_velocity_is_derivative (z : ℝ) (p : Mink) (a : ℝ) (v : Mink) :
    HasDerivAt (fun t : ℝ => compact (z + t * a) (p + t • v)) (compactVelocity z p a v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp_rw [compact_along_line]
  change HasDerivAt (fun t : ℝ => compact z p i + t * compactVelocity z p a v i +
      t ^ 2 * compactAccelerationCoeff a v i) (compactVelocity z p a v i) 0
  have h0 := hasDerivAt_const (0 : ℝ) (compact z p i)
  have h1 := (hasDerivAt_id' (0 : ℝ)).mul_const (compactVelocity z p a v i)
  have h2 := ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const (compactAccelerationCoeff a v i)
  simpa using HasDerivAt.fun_add (HasDerivAt.fun_add h0 h1) h2

theorem bulk_velocity_is_derivative (R z : ℝ) (hz : z ≠ 0) (p : Mink) (a : ℝ) (v : Mink) :
    HasDerivAt (fun t : ℝ => bulk R (z + t * a) (p + t • v)) (bulkVelocity R z p a v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd : HasDerivAt (fun t : ℝ => z + t * a) a 0 := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) z) ((hasDerivAt_id' (0 : ℝ)).mul_const a)
  have hc := (hasDerivAt_const (0 : ℝ) R).fun_div hd (by simpa using hz)
  have hv := hasDerivAt_pi.mp (compact_velocity_is_derivative z p a v) i
  convert HasDerivAt.fun_mul hc hv using 1 <;> first | rfl | (simp [bulkVelocity]; ring)

/-! ## Curvature: Levi-Civita connection of the coordinate patch

Indices are ordered as (z,t,x,y). We construct the connection via the
metric derivative formula, not by postulating constant curvature.
Finite tensor contractions are identities over ℤ; the metric coefficients
and their actual radial derivatives are over ℝ.
-/
namespace Curvature

abbrev I := Fin 4

def kr (i j : I) : ℤ := if i = j then 1 else 0
def flat (i j : I) : ℤ := (if i = 1 then -1 else 1) * kr i j

/-- Radial derivative along coordinate d/dxᵏ of a coefficient depending only
on z := x⁰. Constant in the other coordinate directions. -/
def radialPartial (k : I) (f : ℝ → ℝ) (z : ℝ) : ℝ := (kr k 0 : ℝ) * deriv f z

def metric (R z : ℝ) (i j : I) : ℝ := R ^ 2 / z ^ 2 * (flat i j : ℝ)
def inverseMetric (R z : ℝ) (i j : I) : ℝ := z ^ 2 / R ^ 2 * (flat i j : ℝ)

/-- These are the radial and boundary components of coordinate tangent eᵢ. -/
def directionZ (i : I) : ℝ := (kr i 0 : ℝ)
def directionM (i : I) : Mink := ![(kr i 1 : ℝ), (kr i 2 : ℝ), (kr i 3 : ℝ)]

/-- The curvature computation uses the *same* metric as the actual ambient
derivative above, component by component; no extra metric assumption. -/
theorem metric_is_induced (R z : ℝ) (hz : z ≠ 0) (p : Mink) (i j : I) :
    B (bulkVelocity R z p (directionZ i) (directionM i))
      (bulkVelocity R z p (directionZ j) (directionM j)) = metric R z i j := by
  rw [patch_metric R z hz p, metric]
  congr 1
  fin_cases i <;> fin_cases j <;> norm_num [directionZ, directionM, eta, kr, flat]

theorem radialPartial_is_directional (k : I) (z : ℝ) (f : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f z) :
    radialPartial k f z = deriv (fun t : ℝ => f (z + t * directionZ k)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t * directionZ k) (directionZ k) 0 := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) z)
      ((hasDerivAt_id' (0 : ℝ)).mul_const (directionZ k))
  simpa [radialPartial, directionZ, Function.comp_def, mul_comm] using
    (hf.hasDerivAt.comp_of_eq (0 : ℝ) hd (by simp)).deriv.symm

/-- Integer contraction; universal finite index identity evaluated by kernel. -/
private theorem flat_inv : ∀ i j : I, ∑ m : I, flat i m * flat m j = kr i j := by decide

theorem metric_inverse (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (i j : I) :
    ∑ m : I, inverseMetric R z i m * metric R z m j = (kr i j : ℝ) := by
  calc
    _ = ∑ m : I, ((flat i m * flat m j : ℤ) : ℝ) := by
      apply Finset.sum_congr rfl; intro m _
      simp only [metric, inverseMetric, Int.cast_mul]; field_simp
    _ = _ := by rw [← Int.cast_sum, flat_inv]

theorem metric_deriv (R z : ℝ) (hz : z ≠ 0) (i j : I) :
    deriv (fun w => metric R w i j) z = (-2 * R ^ 2 / z ^ 3) * (flat i j : ℝ) := by
  have hd := (((hasDerivAt_const z (R ^ 2)).fun_div ((hasDerivAt_id' z).fun_pow 2)
      (by simpa using pow_ne_zero 2 hz)).mul_const (flat i j : ℝ)).deriv
  change deriv (fun w : ℝ => R ^ 2 / w ^ 2 * (flat i j : ℝ)) z = _
  rw [hd]; field_simp; ring

/-- Christoffel symbol computed from inverse metric and first derivatives. -/
def christoffel (R z : ℝ) (i j k : I) : ℝ :=
  ∑ m : I, (1 / 2 : ℝ) * inverseMetric R z i m *
    (radialPartial j (fun w => metric R w m k) z +
     radialPartial k (fun w => metric R w m j) z -
     radialPartial m (fun w => metric R w j k) z)

/-- Dimensionless numerator of Γⁱ_jk, leaving only 1/z. -/
def gammaNum (i j k : I) : ℤ :=
  -(kr i j * kr k 0 + kr i k * kr j 0 - kr i 0 * flat j k)
private theorem gamma_contract : ∀ i j k : I,
    (∑ m : I, -(flat i m * (kr j 0 * flat m k + kr k 0 * flat m j - kr m 0 * flat j k))) =
      gammaNum i j k := by decide

theorem christoffel_eq (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (i j k : I) :
    christoffel R z i j k = (gammaNum i j k : ℝ) / z := by
  rw [christoffel, ← gamma_contract, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro m _
  simp only [inverseMetric, radialPartial, metric_deriv R z hz, Int.cast_neg, Int.cast_add, Int.cast_mul,
    Int.cast_sub]
  field_simp; ring

/-- As functions, Γ = c/z only away from the patch boundary. Differentiation
uses local equality at z ≠ 0, not equality merely at one point. -/
theorem christoffel_deriv (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (i j k : I) :
    deriv (fun w => christoffel R w i j k) z = -(gammaNum i j k : ℝ) / z ^ 2 := by
  have h₁ := (hasDerivAt_const z (gammaNum i j k : ℝ)).fun_div (hasDerivAt_id' z) hz
  have h₂ : (fun w => christoffel R w i j k) =ᶠ[nhds z] (fun w => (gammaNum i j k : ℝ) / w) := by
    filter_upwards [eventually_ne_nhds hz] with w hw using christoffel_eq R w hR hw i j k
  simpa using (h₁.congr_of_eventuallyEq h₂).deriv

/-- Convention Rⁱ_jkl = ∂ₖΓⁱ_lj − ∂ₗΓⁱ_kj + Γⁱ_kmΓᵐ_lj − Γⁱ_lmΓᵐ_kj. -/
def riemann (R z : ℝ) (i j k l : I) : ℝ :=
  radialPartial k (fun w => christoffel R w i l j) z -
  radialPartial l (fun w => christoffel R w i k j) z +
  ∑ m : I, (christoffel R z i k m * christoffel R z m l j -
            christoffel R z i l m * christoffel R z m k j)

/-- Integer identities reflect only finite signed-index contractions, not a
physical axiom or a symbolic manipulation outside Lean. -/
private theorem riemann_contract : ∀ i j k l : I,
    -(kr k 0 * gammaNum i l j) + kr l 0 * gammaNum i k j +
      ∑ m : I, (gammaNum i k m * gammaNum m l j - gammaNum i l m * gammaNum m k j) =
    -(kr i k * flat j l - kr i l * flat j k) := by decide

theorem riemann_eq (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (i j k l : I) :
    riemann R z i j k l =
      -((kr i k : ℝ) * metric R z j l - (kr i l : ℝ) * metric R z j k) / R ^ 2 := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (riemann_contract i j k l)
  push_cast at h
  simp only [riemann, radialPartial, christoffel_deriv R z hR hz, christoffel_eq R z hR hz]
  have hsum : (∑ m : I, ((gammaNum i k m : ℝ) / z * ((gammaNum m l j : ℝ) / z) -
      (gammaNum i l m : ℝ) / z * ((gammaNum m k j : ℝ) / z))) =
      (∑ m : I, ((gammaNum i k m : ℝ) * (gammaNum m l j : ℝ) -
      (gammaNum i l m : ℝ) * (gammaNum m k j : ℝ))) / z ^ 2 := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _
    field_simp
  rw [hsum]
  unfold metric
  field_simp
  linear_combination h

def ricci (R z : ℝ) (j l : I) := ∑ i : I, riemann R z i j i l

theorem ricci_eq (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (j l : I) :
    ricci R z j l = -3 / R ^ 2 * metric R z j l := by
  simp only [ricci, riemann_eq R z hR hz, metric]
  fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_four, kr, flat] <;> ring

def scalar (R z : ℝ) := ∑ i : I, ∑ j : I, inverseMetric R z i j * ricci R z i j

theorem scalar_eq (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) :
    scalar R z = -12 / R ^ 2 := by
  simp only [scalar, ricci_eq R z hR hz, inverseMetric, metric]
  simp [Fin.sum_univ_four, kr, flat]; field_simp; ring

/-- Vacuum Einstein equation with Λ = −3/R², derived from the full Riemann
calculation for the induced metric. -/
theorem vacuum_einstein (R z : ℝ) (hR : R ≠ 0) (hz : z ≠ 0) (i j : I) :
    ricci R z i j - (1 / 2 : ℝ) * scalar R z * metric R z i j +
      (-3 / R ^ 2) * metric R z i j = 0 := by
  rw [ricci_eq R z hR hz, scalar_eq R z hR hz]; ring

end Curvature

/-! ## Global null directions and the Einstein cylinder

We distinguish oriented rays from full projective lines. The two results below
are set-theoretic equivalences, not claims of a smooth or covering-space
structure. No universal cover is taken.
-/
namespace Global

def timeSq (X : Ambient) : ℝ := X 0 ^ 2 + X 1 ^ 2
def spaceSq (X : Ambient) : ℝ := X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2

theorem B_eq_split (X : Ambient) : B X X = spaceSq X - timeSq X := by
  unfold B spaceSq timeSq; ring

theorem timeSq_smul (a : ℝ) (X : Ambient) : timeSq (a • X) = a ^ 2 * timeSq X := by
  simp [timeSq]; ring

theorem spaceSq_smul (a : ℝ) (X : Ambient) : spaceSq (a • X) = a ^ 2 * spaceSq X := by
  simp [spaceSq]; ring

theorem null_balanced (X : NullRep) : spaceSq X.val = timeSq X.val :=
  sub_eq_zero.mp ((B_eq_split X.val).symm.trans X.property.1)

theorem timeSq_pos (X : NullRep) : 0 < timeSq X.val := by
  by_contra! hn
  have hn' := null_balanced X
  simp only [timeSq, spaceSq] at hn hn'
  have h0 : X.val 0 = 0 := by nlinarith [sq_nonneg (X.val 1), sq_nonneg (X.val 0)]
  have h1 : X.val 1 = 0 := by nlinarith [sq_nonneg (X.val 0), sq_nonneg (X.val 1)]
  rw [h0, h1] at hn'
  have h2 : X.val 2 = 0 := by nlinarith [sq_nonneg (X.val 3), sq_nonneg (X.val 4)]
  have h3 : X.val 3 = 0 := by nlinarith [sq_nonneg (X.val 2), sq_nonneg (X.val 4)]
  have h4 : X.val 4 = 0 := by nlinarith [sq_nonneg (X.val 2), sq_nonneg (X.val 3)]
  exact X.property.2 (by ext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)

def UnitTime := {t : Fin 2 → ℝ // t 0 ^ 2 + t 1 ^ 2 = 1}
def UnitSpace := {n : Fin 3 → ℝ // n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1}
def Cylinder := {X : Ambient // timeSq X = 1 ∧ spaceSq X = 1}

def cylinderProduct : Cylinder ≃ UnitTime × UnitSpace where
  toFun C := (⟨![C.val 0, C.val 1], by simpa [timeSq] using C.property.1⟩,
    ⟨![C.val 2, C.val 3, C.val 4], by simpa [spaceSq] using C.property.2⟩)
  invFun A := ⟨![A.1.val 0, A.1.val 1, A.2.val 0, A.2.val 1, A.2.val 2],
    by simpa [timeSq] using A.1.property, by simpa [spaceSq] using A.2.property⟩
  left_inv C := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv A := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i <;> rfl

def asNull (C : Cylinder) : NullRep :=
  ⟨C.val, by rw [B_eq_split, C.property.1, C.property.2]; norm_num, by
    intro h
    have hn := C.property.1
    rw [h] at hn
    norm_num [timeSq] at hn⟩

def scale (X : NullRep) : ℝ := Real.sqrt (timeSq X.val)
theorem scale_pos (X : NullRep) : 0 < scale X := Real.sqrt_pos.2 (timeSq_pos X)
theorem scale_sq (X : NullRep) : scale X ^ 2 = timeSq X.val := Real.sq_sqrt (timeSq_pos X).le

/-- Unique unit representative on an oriented ray. -/
def normalize (X : NullRep) : Cylinder :=
  ⟨(scale X)⁻¹ • X.val, by
    have hn := (scale_pos X).ne'
    rw [timeSq_smul, ← scale_sq]; field_simp,
  by
    have hn := (scale_pos X).ne'
    rw [spaceSq_smul, null_balanced, ← scale_sq]; field_simp⟩

theorem scale_normalize (X : NullRep) : scale X • (normalize X).val = X.val := by
  change scale X • ((scale X)⁻¹ • X.val) = X.val
  rw [smul_smul, mul_inv_cancel₀ (scale_pos X).ne', one_smul]

def positiveRaySetoid : Setoid NullRep where
  r X Y := ∃ a : ℝ, 0 < a ∧ Y.val = a • X.val
  iseqv := {
    refl := by intro X; exact ⟨1, one_pos, (one_smul ℝ X.val).symm⟩
    symm := by
      rintro X Y ⟨a, ha, h⟩
      refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    trans := by
      rintro X Y Z ⟨a, ha, h⟩ ⟨b, hb, k⟩
      exact ⟨b * a, mul_pos hb ha, by rw [k, h, smul_smul]⟩ }

def OrientedBoundary := Quotient positiveRaySetoid
def orientedClass (C : Cylinder) : OrientedBoundary := Quotient.mk positiveRaySetoid (asNull C)

private theorem cyl_scale_sq {C D : Cylinder} {a : ℝ} (h : D.val = a • C.val) : a ^ 2 = 1 := by
  have h₁ := congrArg timeSq h
  rw [timeSq_smul, C.property.1, D.property.1, mul_one] at h₁
  exact h₁.symm

theorem oriented_class_bijective : Function.Bijective orientedClass := by
  constructor
  · intro C D h
    obtain ⟨a, ha, hCD⟩ := Quotient.exact h
    change D.val = a • C.val at hCD
    have hsq := cyl_scale_sq hCD
    have ha' : a = 1 := by rcases sq_eq_one_iff.mp hsq with h' | h' <;> linarith
    rw [ha', one_smul] at hCD
    exact Subtype.ext hCD.symm
  · intro q
    induction q using Quotient.inductionOn with
    | _ X =>
      refine ⟨normalize X, Quotient.sound ?_⟩
      exact ⟨scale X, scale_pos X, (scale_normalize X).symm⟩

/-- Oriented real null rays are in bijection with S¹×S². -/
def orientedCylinder : OrientedBoundary ≃ UnitTime × UnitSpace :=
  (Equiv.ofBijective orientedClass oriented_class_bijective).symm.trans cylinderProduct

/-- Simultaneous antipodal identification on the two sphere factors. -/
def antipodalSetoid : Setoid Cylinder where
  r C D := D.val = C.val ∨ D.val = -C.val
  iseqv := {
    refl C := Or.inl rfl
    symm := by
      rintro C D (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by simp [h])
    trans := by
      rintro C D E (h | h) (k | k) <;> simp [h, k] }

def projectiveClass (C : Cylinder) : ProjectiveBoundary := Quotient.mk raySetoid (asNull C)

theorem projective_class_eq_iff (C D : Cylinder) :
    projectiveClass C = projectiveClass D ↔ D.val = C.val ∨ D.val = -C.val := by
  constructor
  · intro h
    obtain ⟨a, _, hCD⟩ := Quotient.exact h
    change D.val = a • C.val at hCD
    rcases sq_eq_one_iff.mp (cyl_scale_sq hCD) with h' | h'
    · exact Or.inl (by simpa [h'] using hCD)
    · exact Or.inr (by simpa [h'] using hCD)
  · rintro (h | h)
    · exact Quotient.sound ⟨(1 : ℝ), one_ne_zero, by change D.val = (1 : ℝ) • C.val; simpa using h⟩
    · exact Quotient.sound ⟨(-1 : ℝ), by norm_num,
        by change D.val = (-1 : ℝ) • C.val; simpa using h⟩

def projectiveFromCylinder : Quotient antipodalSetoid → ProjectiveBoundary :=
  Quotient.lift projectiveClass (fun C D h => (projective_class_eq_iff C D).2 h)

theorem projective_from_cylinder_bijective : Function.Bijective projectiveFromCylinder := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro C D h
    exact Quotient.sound ((projective_class_eq_iff C D).1 h)
  · intro q
    induction q using Quotient.inductionOn with
    | _ X =>
      refine ⟨Quotient.mk antipodalSetoid (normalize X), Quotient.sound ?_⟩
      exact ⟨scale X, (scale_pos X).ne', (scale_normalize X).symm⟩

/-- The *unoriented* compactification is (S¹×S²)/{±1}, not S¹×S² itself. -/
def projectiveCylinder : ProjectiveBoundary ≃ Quotient antipodalSetoid :=
  (Equiv.ofBijective projectiveFromCylinder projective_from_cylinder_bijective).symm

/-- With s=exp(-ρ), this is the regularized radial curve, with endpoint C.
For 0<s≤1 its unregularized coordinates are R cosh(ρ) t and R sinh(ρ) n. -/
def compactRadial (s : ℝ) (C : Cylinder) : Ambient :=
  ![(1+s^2)*C.val 0, (1+s^2)*C.val 1, (1-s^2)*C.val 2,
    (1-s^2)*C.val 3, (1-s^2)*C.val 4]

def radial (R s : ℝ) (C : Cylinder) : Ambient := (R / (2*s)) • compactRadial s C

theorem radial_on_quadric (R s : ℝ) (hs : s ≠ 0) (C : Cylinder) :
    B (radial R s C) (radial R s C) = -R^2 := by
  have h : B (compactRadial s C) (compactRadial s C) =
      (1-s^2)^2 * spaceSq C.val - (1+s^2)^2 * timeSq C.val := by
    simp [B, compactRadial, spaceSq, timeSq]; ring
  rw [radial, B_smul, h, C.property.1, C.property.2]; field_simp; ring

theorem compactRadial_zero (C : Cylinder) : compactRadial 0 C = C.val := by
  ext i; fin_cases i <;> simp [compactRadial]

theorem radial_rescale (R s : ℝ) (hR : R ≠ 0) (hs : s ≠ 0) (C : Cylinder) :
    (2*s/R) • radial R s C = compactRadial s C := by
  rw [radial, smul_smul]
  have h : 2*s/R * (R / (2*s)) = 1 := by field_simp
  rw [h, one_smul]

theorem compactRadial_continuous (C : Cylinder) : Continuous (fun s => compactRadial s C) := by
  apply continuous_pi; intro i; fin_cases i <;> simp [compactRadial] <;> fun_prop

/-- Every oriented null direction actually occurs as the rescaled endpoint
of quadric points. One-sided s→0⁺, not just a pointwise formal substitution. -/
theorem radial_boundary_limit (R : ℝ) (hR : R ≠ 0) (C : Cylinder) :
    Filter.Tendsto (fun s : ℝ => (2*s/R) • radial R s C)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C.val) := by
  have hcont := (compactRadial_continuous C).continuousAt (x := 0)
  rw [ContinuousAt, compactRadial_zero] at hcont
  apply (hcont.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (radial_rescale R s hR (show s ≠ 0 from ne_of_gt hs) C).symm

end Global

end AdS4CFT3.Geometry
