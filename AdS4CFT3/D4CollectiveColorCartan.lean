import AdS4CFT3.D4CollectiveColorWard
import AdS4CFT3.DibaryonCartanDressing

/-! # What the finite-color Ward match does and does not gauge

The single-Goldstino Ward functions have the determinant character.
The distinction from a *local gauge-invariant* ABJM insertion matters
for product U(N)_k×U(N)_−k with integral magnetic cocharacters.
We test the actual functions, not only an assigned charge vector:
a nonzero operator has a nonzero matrix experiment by explicit
coefficient separation, so a surviving Cartan phase cannot be
hidden by an identically vanishing product. For q identical insertions
an integer bare CS dressing exists iff k divides q. This conclusion
does not concern Wilson endpoints, quotient global forms, other charged
matter, monopole dynamics, or locality beyond this charge test. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorCartan
open D4CollectiveBoundarySymbols (Symbols)
open D4CollectiveColorOperators (Experiment operator)
open D4CollectiveColorWard (gauge)
open DibaryonCartanDressing (Flux Torus detChar monopole residual Cancels)
open Matrix

def left {n : ℕ} (g : Torus n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i=>(g i:ℂ)

def right {n : ℕ} (h : Torus n) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i=>(h i:ℂ)⁻¹

def turn {d : ℕ} (g h : Torus (d+1)) (Y : Experiment d) : Experiment d :=
  (gauge (left g) (right h) Y.1,gauge (left g) (right h) Y.2)

theorem actual_phase {d : ℕ} (v : Symbols d) (g h : Torus (d+1)) (Y : Experiment d) :
    operator d v (turn g h Y)=detChar g h*operator d v Y := by
  rw [turn,D4CollectiveColorWard.physical_covariance,left,right,
    Matrix.det_diagonal,Matrix.det_diagonal,DibaryonCartanDressing.actual_determinants]

theorem witnessed {d : ℕ} {v : Symbols d} (hv : v≠0) :
    ∃ Y : Experiment d, operator d v Y≠0 := by
  by_contra! h
  apply hv
  apply D4CollectiveColorOperators.operator_injective d
  rw [map_zero]; exact funext h

/-- The phase of the CS insertion is independent of the matrix fields;
the bare factor is the actual q-fold value of the measured covariant. -/
def dressed {d : ℕ} (k q : ℕ) (l r : Flux (d+1)) (g h : Torus (d+1))
    (v : Symbols d) (Y : Experiment d) : ℂ :=
  (operator d v (turn g h Y))^q*monopole k l r g h

theorem response {d : ℕ} (k q : ℕ) (l r : Flux (d+1)) (g h : Torus (d+1))
    (v : Symbols d) (Y : Experiment d) :
    dressed k q l r g h v Y=residual k q l r g h*(operator d v Y)^q := by
  rw [dressed,actual_phase,mul_pow,DibaryonCartanDressing.residual]; ring

def neutral {d : ℕ} (k q : ℕ) (l r : Flux (d+1)) (v : Symbols d) : Prop :=
  ∀ (g h : Torus (d+1)) (Y : Experiment d),dressed k q l r g h v Y=(operator d v Y)^q

theorem iff_cancels {d : ℕ} (k q : ℕ) (l r : Flux (d+1)) {v : Symbols d} (hv : v≠0) :
    neutral k q l r v ↔ Cancels k q l r := by
  constructor
  · intro h g h'
    obtain ⟨Y,hy⟩:=witnessed hv
    have e:=h g h' Y; rw [response] at e
    exact mul_right_cancel₀ (pow_ne_zero q hy) (e.trans (one_mul _).symm)
  · intro H g h Y; rw [response,H g h,one_mul]

theorem components {d : ℕ} (k q : ℕ) (l r : Flux (d+1)) {v : Symbols d} (hv : v≠0) :
    neutral k q l r v ↔ ∀ i, (k:ℤ)*l i= -(q:ℤ) ∧ (k:ℤ)*r i= -(q:ℤ) := by
  rw [iff_cancels k q l r hv,DibaryonCartanDressing.pointwise]

theorem dressable {d : ℕ} (k q : ℕ) {v : Symbols d} (hv : v≠0) :
    (∃ l r : Flux (d+1),neutral k q l r v) ↔ k∣q := by
  simpa only [iff_cancels k q _ _ hv] using
    DibaryonCartanDressing.exists_iff (N:=d+1) (by omega) k q

theorem single_gate {d : ℕ} (k : ℕ) {v : Symbols d} (hv : v≠0) :
    (∃ l r : Flux (d+1),neutral k 1 l r v) ↔ k=1 := by
  rw [dressable k 1 hv]; exact Nat.dvd_one

theorem divisible_example {d : ℕ} (k : ℕ) (v : Symbols d) :
    neutral k k (fun _=> -1) (fun _=> -1) v := by
  intro g h Y
  rw [response,DibaryonCartanDressing.multiple k g h,one_mul]

/-- Every nonzero bulk one-particle section has a nonvanishing color
realization, so the same obstruction applies to all such sections,
not just a single highest-weight sample. -/
theorem bulk_single_gate {d : ℕ} (k : ℕ)
    {s : D4CollectiveAnalytic.BivectorSections ((d+1:ℕ):ℤ)} (hs : s≠0) :
    (∃ l r : Flux (d+1), neutral k 1 l r ((D4CollectiveFlavorMatch.boundaryBulk d).symm s))
      ↔ k=1 := by
  apply single_gate
  intro h
  apply hs
  calc
    s = D4CollectiveFlavorMatch.boundaryBulk d ((D4CollectiveFlavorMatch.boundaryBulk d).symm s) :=
      ((D4CollectiveFlavorMatch.boundaryBulk d).apply_symm_apply _).symm
    _ = 0 := by rw [h]; exact (D4CollectiveFlavorMatch.boundaryBulk d).toLinearMap.map_zero

end AdS4CFT3.D4CollectiveColorCartan
#print axioms AdS4CFT3.D4CollectiveColorCartan.components
#print axioms AdS4CFT3.D4CollectiveColorCartan.bulk_single_gate
