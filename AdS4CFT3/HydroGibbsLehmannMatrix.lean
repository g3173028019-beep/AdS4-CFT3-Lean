import AdS4CFT3.HydroGibbsZeroFrequencyAtom
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex off-diagonal Lehmann spectra and matrix detailed balance

A mixed Wightman spectrum need not be real even for Hermitian A,B.
Its negative-frequency partner conjugates the off-diagonal phase.
We identify the finite transition shell with an explicit Gram matrix,
proving full positivity and the frequency-local Cauchy–Schwarz bound
without assuming A and B commute or the gaps are nondegenerate.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
namespace AdS4CFT3.Planar.Hydro.Spectral.Lehmann
open Gibbs FiniteGaps

abbrev Observable (ι : Type*) := ι → ι → ℂ
def Hermitian {ι : Type*} (A : Observable ι) : Prop := ∀ i j, A j i=conj (A i j)

variable {ι : Type*} [Fintype ι]

def gapWeight (β : ℝ) (E : ι → ℝ) (ω : ℝ) (i j : ι) : ℝ :=
  if E j-E i=ω then population β E i else 0

theorem gap_nonnegative [Nonempty ι] (β : ℝ) (E : ι → ℝ) (ω : ℝ) (i j : ι) :
    0≤gapWeight β E ω i j := by
  unfold gapWeight; split
  · exact (population_positive _ _ _).le
  · exact le_rfl

theorem gap_reversal (β : ℝ) (E : ι → ℝ) (ω : ℝ) (i j : ι) :
    gapWeight β E (-ω) j i = Real.exp (-β*ω)*gapWeight β E ω i j := by
  by_cases g : E j-E i=ω
  · have r : E i-E j= -ω := by linarith
    simp only [gapWeight,r,g,ite_true]
    rw [←g]; exact population_balance β E i j
  · have r : E i-E j≠ -ω := fun h => g (by linarith)
    simp [gapWeight,g,r]

def spectrum (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι) : ℂ :=
  ∑ i, ∑ j, (gapWeight β E ω i j:ℂ)*conj (A i j)*B i j

theorem conjugate_swap (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι) :
    conj (spectrum β E ω A B)=spectrum β E ω B A := by
  unfold spectrum
  simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- The order of the two operators on the reverse transition must be
swapped; an unconjugated scalar detailed-balance law is not valid for
arbitrary mixed complex matrix elements. -/
theorem matrix_detailed_balance (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι)
    (ah : Hermitian A) (bh : Hermitian B) :
    spectrum β E (-ω) A B = (Real.exp (-β*ω):ℂ)*spectrum β E ω B A := by
  unfold spectrum
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [gap_reversal,ah i j,bh i j,Complex.conj_conj,Complex.ofReal_mul]
  ring

theorem real_symmetric_balance (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι)
    (ah : Hermitian A) (bh : Hermitian B) :
    (spectrum β E (-ω) A B).re = Real.exp (-β*ω)*(spectrum β E ω A B).re ∧
    (spectrum β E (-ω) A B).im = -(Real.exp (-β*ω)*(spectrum β E ω A B).im) := by
  rw [matrix_detailed_balance β E ω A B ah bh,←conjugate_swap]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,neg_zero,sub_zero,add_zero,mul_neg,and_self]

/-- The shell vector uses a square root of the actual Gibbs transition
probability. All pairs on a given (possibly highly degenerate) shell
remain separate components; no random-phase approximation is used. -/
def vector (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A : Observable ι) :
    EuclideanSpace ℂ (ι×ι) := WithLp.toLp 2 (fun p =>
      (Real.sqrt (gapWeight β E ω p.1 p.2):ℂ)*A p.1 p.2)

theorem gram [Nonempty ι] (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι) :
    spectrum β E ω A B=inner ℂ (vector β E ω A) (vector β E ω B) := by
  rw [vector,vector,EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct spectrum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change (gapWeight β E ω i j:ℂ)*conj (A i j)*B i j =
    ((Real.sqrt (gapWeight β E ω i j):ℂ)*B i j)*
      conj ((Real.sqrt (gapWeight β E ω i j):ℂ)*A i j)
  have sq : (Real.sqrt (gapWeight β E ω i j):ℂ)^2=(gapWeight β E ω i j:ℂ) := by
    exact_mod_cast Real.sq_sqrt (gap_nonnegative β E ω i j)
  rw [map_mul,Complex.conj_ofReal]
  linear_combination (norm:=ring) -(conj (A i j)*B i j)*sq

theorem diagonal_norm [Nonempty ι] (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A : Observable ι) :
    (spectrum β E ω A A).re=‖vector β E ω A‖^2 ∧ (spectrum β E ω A A).im=0 := by
  rw [gram,inner_self_eq_norm_sq_to_K]
  simp [←Complex.ofReal_pow]

/-- The diagonal Gram entry coincides with the independently defined
normalized Wightman intensity, including exactly at zero gap. -/
theorem diagonal_intensity (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A : Observable ι) :
    spectrum β E ω A A = (intensity β E (fun i j => ‖A i j‖^2) ω:ℂ) := by
  unfold spectrum intensity transition
  simp_rw [Finset.sum_div]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases g : E j-E i=ω
  · simp only [gapWeight,g,ite_true,mul_assoc,Complex.conj_mul']
    simp only [population,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · simp [gapWeight,g]

/-- Matrix positivity constrains the phase-sensitive mixed response at
each frequency. No integration over both frequency signs is necessary. -/
theorem cross_bound [Nonempty ι] (β : ℝ) (E : ι → ℝ) (ω : ℝ) (A B : Observable ι) :
    ‖spectrum β E ω A B‖^2 ≤
      intensity β E (fun i j => ‖A i j‖^2) ω * intensity β E (fun i j => ‖B i j‖^2) ω := by
  have a := (diagonal_norm β E ω A).1
  have b := (diagonal_norm β E ω B).1
  rw [diagonal_intensity,Complex.ofReal_re] at a b
  rw [a,b,gram,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- In particular, an absent diagonal spectral line cannot hide a mixed
line on the same frequency shell. This is stronger than symmetry alone. -/
theorem no_mixed_without_diagonal [Nonempty ι] (β : ℝ) (E : ι → ℝ) (ω : ℝ)
    (A B : Observable ι) (absent : intensity β E (fun i j => ‖A i j‖^2) ω=0) :
    spectrum β E ω A B=0 := by
  have L := cross_bound β E ω A B
  rw [absent,zero_mul] at L
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (spectrum β E ω A B)])

end AdS4CFT3.Planar.Hydro.Spectral.Lehmann
