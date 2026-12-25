import AdS4CFT3.HydroDensityKuboMean

/-!
# Exactly what the zero-frequency retarded commutator misses

In a finite Gibbs model an imaginary-time (Kubo) static weight can contain
energy-degenerate transitions. An unbroadened retarded commutator loses
them. The difference is precisely β times the zero-gap Wightman atom.
All matrix-element strengths may be supplied directly (e.g. |Aᵢⱼ|²).
This is a finite spectral statement, not an argument for dropping an atom
when interchanging the q=0 and ω=0 limits of an infinite system.
-/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
namespace AdS4CFT3.Planar.Hydro.Spectral.FiniteGaps
open Gibbs Kubo

variable {ι : Type*} [Fintype ι]

def population (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-β*E i)/partition β E

theorem population_positive [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    0<population β E i := div_pos (Real.exp_pos _) (partition_positive β E)

theorem population_sum [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    ∑ i, population β E i=1 := by
  unfold population; rw [←Finset.sum_div]
  exact div_self (partition_positive β E).ne'

theorem population_balance (β : ℝ) (E : ι → ℝ) (i j : ι) :
    population β E j = Real.exp (-β*(E j-E i))*population β E i := by
  unfold population; rw [reverse_weight (β:=β) (u:=E i) (v:=E j) (ω:=E j-E i) rfl]; ring

/-- Finite-gap retarded static dispersion coefficient. At an exact
degeneracy the retarded commutator for this pair vanishes identically. -/
def commStatic (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if E j-E i=0 then 0 else
    ((population β E i-population β E j)/(E j-E i))*A i j

def euclideanStatic (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  β*transitionAverage β E A

def zeroAtom (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if E j-E i=0 then population β E i*A i j else 0

theorem zeroAtom_eq (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) :
    zeroAtom β E A = intensity β E A 0 := by
  unfold zeroAtom intensity transition
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases g : E j-E i=0 <;> simp [g,population] <;> ring

theorem euclidean_sum (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) :
    euclideanStatic β E A = ∑ i, ∑ j,
      β*population β E i*A i j*kernel β (E j-E i) := by
  unfold euclideanStatic transitionAverage population
  simp_rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem nonzero_gap {β : ℝ} (bp : 0<β) (E : ι → ℝ) (i j : ι)
    (g : E j-E i≠0) :
    β*population β E i*kernel β (E j-E i) =
      (population β E i-population β E j)/(E j-E i) := by
  rw [population_balance β E i j,kernel,ite_eq_right g]
  field_simp [bp.ne',g]

/-- Exact finite Kubo-minus-retarded identity. The zero atom is the
ordinary transition intensity of the same microscopic operator A. -/
theorem static_decomposition {β : ℝ} (bp : 0<β) (E : ι → ℝ) (A : ι → ι → ℝ) :
    euclideanStatic β E A = commStatic β E A + β*intensity β E A 0 := by
  rw [euclidean_sum,←zeroAtom_eq]
  unfold commStatic zeroAtom
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases g : E j-E i=0
  · simp [g]; ring
  · simp only [ite_eq_right g,mul_zero,add_zero]
    rw [←nonzero_gap bp E i j g]; ring

theorem static_order [Nonempty ι] {β : ℝ} (bp : 0<β) (E : ι → ℝ)
    (A : ι → ι → ℝ) (an : ∀ i j, 0≤A i j) :
    0≤commStatic β E A ∧ commStatic β E A≤euclideanStatic β E A := by
  constructor
  · unfold commStatic
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    split
    · rfl
    · rename_i g; rw [←nonzero_gap bp E i j g]
      exact mul_nonneg (mul_nonneg (mul_nonneg bp.le (population_positive _ _ _).le)
        (kernel_positive bp _).le) (an i j)
  · rw [static_decomposition bp]; exact le_add_of_nonneg_right
      (mul_nonneg bp.le (intensity_nonnegative _ E A an _))

/-- No assumption of nondegeneracy: all zero-gap matrix elements, not
just the diagonal, obstruct identifying the two static susceptibilities. -/
theorem no_atom_iff {β : ℝ} (bp : 0<β) (E : ι → ℝ) (A : ι → ι → ℝ) :
    commStatic β E A=euclideanStatic β E A ↔ intensity β E A 0=0 := by
  rw [static_decomposition bp]
  constructor
  · intro h
    exact (mul_eq_zero.mp (by linarith : β*intensity β E A 0=0)).resolve_left bp.ne'
  · intro h; simp [h]

/-- The real part of the finite Lehmann susceptibility at positive
imaginary-frequency regulator η. It is defined from population
differences, not by inserting the static answer. -/
def regulated (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) (η : ℝ) : ℝ :=
  ∑ i, ∑ j, (population β E i-population β E j)*A i j*(E j-E i) /
    ((E j-E i)^2+η^2)

theorem regulator_limit (β : ℝ) (E : ι → ℝ) (A : ι → ι → ℝ) :
    Tendsto (regulated β E A) (𝓝[>](0:ℝ)) (𝓝 (commStatic β E A)) := by
  change Tendsto (fun η : ℝ => ∑ i, ∑ j, _) _ (𝓝 (∑ i, ∑ j, _))
  apply tendsto_finsetSum _; intro i _
  apply tendsto_finsetSum _; intro j _
  by_cases g : E j-E i=0
  · simp [g]
  · rw [ite_eq_right g]
    have e : (population β E i-population β E j)*A i j*(E j-E i)/((E j-E i)^2+(0:ℝ)^2)
        =(population β E i-population β E j)/(E j-E i)*A i j := by
      simp only [zero_pow (by decide : 2≠0),add_zero]; field_simp [g]
    rw [←e]
    have c : ContinuousAt (fun η : ℝ => (population β E i-population β E j)*A i j*(E j-E i) /
        ((E j-E i)^2+η^2)) 0 := by
      fun_prop (disch := simp [g])
    exact c.continuousWithinAt

/-- Conserved observable: if its matrix elements vanish between distinct
energy levels, the entire static signal is an elastic atom. -/
theorem conserved_static {β : ℝ} (bp : 0<β) (E : ι → ℝ) (A : ι → ι → ℝ)
    (commutes : ∀ i j, E j-E i≠0 → A i j=0) :
    commStatic β E A=0 ∧ euclideanStatic β E A=β*intensity β E A 0 ∧
    ∀ η, regulated β E A η=0 := by
  have z : commStatic β E A=0 := by
    unfold commStatic
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    by_cases g : E j-E i=0 <;> simp [g,commutes i j]
  refine ⟨z,by rw [static_decomposition bp,z,zero_add],?_⟩
  intro η
  unfold regulated
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  by_cases g : E j-E i=0
  · simp [g]
  · simp [commutes i j g]

end AdS4CFT3.Planar.Hydro.Spectral.FiniteGaps
