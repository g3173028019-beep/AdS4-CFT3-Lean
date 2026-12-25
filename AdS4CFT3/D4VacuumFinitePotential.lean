import AdS4CFT3.D4VacuumColorBlocks
import AdS4CFT3.D4VacuumHorizontalSplit

/-! # Finite-rank Hessian as a sum over unordered color pairs

Combine both orientations of each *actual* matrix entry without
double counting. Arbitrary N, multiplicities, origin branes and
enhanced Hopf-phase blocks are allowed. In the normalization of
the archive, one coefficient 6Δ multiplies the squared length of
the unique orthogonal representative on every separated block.
On an enhanced block the entire quadratic form vanishes, and no
division by its discriminant is made in the piecewise formula. -/
noncomputable section
namespace AdS4CFT3.D4VacuumFinitePotential
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumMatterVariation (Field tangent project quadratic size)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumFlavorMetric (absSq proj star_proj)
open D4VacuumMatterDiscriminant (energy lengthSq)
open D4VacuumHorizontalSplit (rest)
open D4VacuumPairKernel (Out top both)
open Matrix
abbrev F:=Fin 4

theorem proj_zero : proj (0:Out)=0 := by
  funext k i j
  by_cases p:k=i <;> by_cases q:k=j <;>
    simp [D4VacuumFlavorMetric.proj,D4VacuumFlavorMetric.delta,D4VacuumFlavorMetric.trF,
      D4VacuumFlavorMetric.turn,D4VacuumFlavorMetric.put,p,q]

theorem size_zero : absSq (0:Out)=0 := by simp [absSq]
theorem size_star (T : Out) : absSq (star T)=absSq T := by simp [absSq]
theorem size_nonnegative (T : Out) : 0≤absSq T := by
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _

theorem entry {n : ℕ} (v : Fin n→V) (Z : Field n) (i j : Fin n) (b c d : F) :
    project n (tangent (diagonalField v) Z) b c d i j=
    proj (top (v i) (v j) (block Z i j)) b c d := by
  rw [D4VacuumColorBlocks.projected_entry]
  by_cases p:b=c <;> by_cases q:b=d <;>
    simp only [D4VacuumFlavorMetric.proj,D4VacuumFlavorMetric.delta,D4VacuumFlavorMetric.trF,
      D4VacuumFlavorMetric.turn,D4VacuumFlavorMetric.put,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,ite_true,ite_false,p,q] <;> ring

def oneSide {n : ℕ} (v : Fin n→V) (Z : Field n) (i j : Fin n) :=
  absSq (proj (top (v i) (v j) (block Z i j)))

theorem oneSide_diag {n : ℕ} (v : Fin n→V) (Z : Field n) (i : Fin n) :
    oneSide v Z i i=0 := by
  have E:top (v i) (v i) (block Z i i)=0:=by
    funext b c d;rw [← D4VacuumColorBlocks.upper];apply D4VacuumColorBlocks.no_diagonal_force
  rw [oneSide,E,proj_zero,size_zero]

theorem reverse {n : ℕ} (v : Fin n→V) (Z : Field n) (i j : Fin n) :
    (both (v i) (v j) (block Z i j)).2=star (top (v j) (v i) (block Z j i)) := by
  funext b c d
  rw [← D4VacuumColorBlocks.lower,D4VacuumColorBlocks.upper];rfl

theorem both_sides {n : ℕ} (v : Fin n→V) (Z : Field n) (i j : Fin n) :
    energy (v i) (v j) (block Z i j)=oneSide v Z i j+oneSide v Z j i := by
  rw [energy,reverse,star_proj,size_star];rfl

private theorem commute {I F : Type*} [Fintype I] [Fintype F]
    (f : F→F→F→I→I→ℝ) :
    (∑ b,∑ c,∑ d,∑ i,∑ j,f b c d i j)=∑ i,∑ j,∑ b,∑ c,∑ d,f b c d i j := by
  have one (g : F→F→F→I→ℝ) :
      (∑ b,∑ c,∑ d,∑ i,g b c d i)=∑ i,∑ b,∑ c,∑ d,g b c d i := by
    conv_lhs => enter [2,b,2,c];rw [Finset.sum_comm]
    conv_lhs => enter [2,b];rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [one (fun b c d i=> ∑ j,f b c d i j)]
  apply Finset.sum_congr rfl;intro i _;exact one _

theorem ordered {n : ℕ} (v : Fin n→V) (Z : Field n) :
    quadratic (diagonalField v) Z=∑ i,∑ j,oneSide v Z i j := by
  simp only [quadratic,size,ABJM.hilbertSchmidtSq,oneSide,absSq,entry]
  exact commute _

private theorem split_order {n : ℕ} (A : Fin n→Fin n→ℝ) (zero : ∀ i,A i i=0) :
    (∑ i,∑ j,A i j)=∑ i,∑ j,if i < j then A i j+A j i else 0 := by
  have split (i j : Fin n) :
      A i j=(if i < j then A i j else 0)+(if j < i then A i j else 0) := by
    rcases lt_trichotomy i j with e|e|e
    · simp [e,not_lt.mpr e.le]
    · subst j;simp [zero]
    · simp [e,not_lt.mpr e.le]
  calc
    _ = ∑ i,∑ j,((if i < j then A i j else 0)+(if j < i then A i j else 0)):=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;exact split i j
    _ = (∑ i,∑ j,if i < j then A i j else 0)+(∑ j,∑ i,if j < i then A i j else 0):=by
      simp only [Finset.sum_add_distrib];rw [Finset.sum_comm (f:=fun i j=>if j < i then A i j else 0)]
    _ = _:=by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
      by_cases h:i < j <;> simp [h]

theorem unordered {n : ℕ} (v : Fin n→V) (Z : Field n) :
    quadratic (diagonalField v) Z=
      ∑ i,∑ j,if i < j then energy (v i) (v j) (block Z i j) else 0 := by
  simp only [both_sides];exact (ordered v Z).trans (split_order _ (oneSide_diag v Z))

def blockValue (a b : V) (x : D4VacuumPairKernel.Pair) :=
  if gap a b=0 then 0 else 6*gap a b*lengthSq (rest a b x)

theorem energy_value (a b : V) (x : D4VacuumPairKernel.Pair) : energy a b x=blockValue a b x := by
  by_cases h:gap a b=0
  · simpa [blockValue,h] using D4VacuumHorizontalSplit.enhanced_energy h x
  · simpa [blockValue,h] using D4VacuumHorizontalSplit.mass_split h x

/-- The exact coefficient of t² in the genuine rank-N sextic
potential with arbitrary (not necessarily diagonal) variation. -/
theorem all_pairs {n : ℕ} (v : Fin n→V) (Z : Field n) :
    quadratic (diagonalField v) Z=
      ∑ i,∑ j,if i < j then blockValue (v i) (v j) (block Z i j) else 0 := by
  rw [unordered];simp only [energy_value]

theorem energy_nonnegative (a b : V) (x : D4VacuumPairKernel.Pair) : 0≤energy a b x :=
  add_nonneg (size_nonnegative _) (size_nonnegative _)

theorem null_directions {n : ℕ} (v : Fin n→V) (Z : Field n) :
    quadratic (diagonalField v) Z=0 ↔
      ∀ i j,i < j → gap (v i) (v j)≠0 → ∃ α β : ℂ,block Z i j=D4VacuumPairKernel.gauge (v i) (v j) α β := by
  rw [unordered]
  let val (i j : Fin n) := if i < j then energy (v i) (v j) (block Z i j) else 0
  have pos (i j : Fin n) : 0≤val i j:=by dsimp [val];split <;> simp [energy_nonnegative]
  change (∑ i,∑ j,val i j)=0 ↔ _
  constructor
  · intro E i j ij h
    have row:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>pos i j)).mp E i (Finset.mem_univ _)
    have atij:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>pos i j)).mp row j (Finset.mem_univ _)
    exact (D4VacuumHorizontalSplit.zero_iff_gauge h _).mp (by simpa [val,ij] using atij)
  · intro H;apply Finset.sum_eq_zero;intro i _;apply Finset.sum_eq_zero;intro j _
    by_cases ij:i < j
    · simp only [val,ij,ite_true]
      by_cases h:gap (v i) (v j)=0
      · exact D4VacuumHorizontalSplit.enhanced_energy h _
      · exact (D4VacuumHorizontalSplit.zero_iff_gauge h _).mpr (H i j ij h)
    · simp [val,ij]

end AdS4CFT3.D4VacuumFinitePotential
#print axioms AdS4CFT3.D4VacuumFinitePotential.all_pairs
#print axioms AdS4CFT3.D4VacuumFinitePotential.null_directions
