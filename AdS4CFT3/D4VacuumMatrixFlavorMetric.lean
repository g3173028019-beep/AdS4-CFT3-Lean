import AdS4CFT3.D4VacuumFinitePotential

/-! # Matrix-valued four-flavor projection metric

Lift the actual 2Υ trace-subtraction identity from a single
color entry to arbitrary finite color rank. For a tensor skew in
its last two flavors, the full norm is four times the raw norm
minus twice the norm of the flavor trace, independently of color
basis and without assuming that the matrix components commute. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMatrixFlavorMetric
open Matrix
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Tensor size project)
open D4VacuumPairKernel (Out)
open D4VacuumFlavorMetric (Alt trF proj absSq tri dot)
open D4CollectiveHiggsGram (radius)
abbrev F:=Fin 4
def atColor {n : ℕ} (T : Tensor n) (p q : Fin n) : Out := fun k i j=>T k i j p q
def matrixTraceSize {n : ℕ} (T : Tensor n) := ∑ d,hilbertSchmidtSq (D4VacuumMatterVariation.trace T d)
def Skew {n : ℕ} (T : Tensor n) : Prop := ∀ k i j,T k j i= -T k i j

theorem proj_color {n : ℕ} (T : Tensor n) (p q : Fin n) :
    atColor (project n T) p q=proj (atColor T p q) := by
  funext b c d
  change D4VacuumMatterVariation.component T b c d p q=_
  unfold D4VacuumMatterVariation.component proj D4VacuumFlavorMetric.delta
    D4VacuumFlavorMetric.turn D4VacuumFlavorMetric.put D4VacuumMatterVariation.trace trF atColor
  simp only [two_nsmul,Matrix.add_apply,Matrix.sub_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp only [Matrix.sum_apply,Matrix.zero_apply] <;> ring

theorem trace_color {n : ℕ} (T : Tensor n) (p q : Fin n) (d:F) :
    trF (atColor T p q) d=D4VacuumMatterVariation.trace T d p q := by
  simp [trF,atColor,D4VacuumMatterVariation.trace,Matrix.sum_apply]

theorem skew_color {n : ℕ} {T : Tensor n} (H : Skew T) (p q : Fin n) : Alt (atColor T p q) := by
  intro k i j;change T k j i p q= -T k i j p q;rw [H];rfl
theorem skew_star {T : Out} (H : Alt T) : Alt (star T) := by
  intro k i j;simp only [Pi.star_apply,H k i j,star_neg]

theorem flavor_metric {T : Out} (h : Alt T) :
    absSq (proj T)=4*absSq T-2*radius (trF T) := by
  apply Complex.ofReal_injective
  rw [D4VacuumFlavorMetric.size_eq,← D4VacuumFlavorMetric.star_proj,
    D4VacuumFlavorMetric.metric (skew_star h) h,D4VacuumFlavorMetric.star_trF,
    D4VacuumMatterDiscriminant.dot_norm,← D4VacuumFlavorMetric.size_eq]
  push_cast;rfl

theorem three_one {I J : Type*} [Fintype I] [Fintype J] (g : I→I→I→J→ℝ) :
    (∑ b,∑ c,∑ d,∑ p,g b c d p)=∑ p,∑ b,∑ c,∑ d,g b c d p := by
  conv_lhs => enter [2,b,2,c];rw [Finset.sum_comm]
  conv_lhs => enter [2,b];rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem size_entries {n : ℕ} (T : Tensor n) :
    size T=∑ p,∑ q,absSq (atColor T p q) := by
  simp only [size,absSq,atColor,ABJM.hilbertSchmidtSq]
  rw [three_one (fun b c d p=>∑ q,Complex.normSq (T b c d p q))]
  apply Finset.sum_congr rfl;intro p _;exact three_one _

theorem trace_entries {n : ℕ} (T : Tensor n) :
    matrixTraceSize T=∑ p,∑ q,radius (trF (atColor T p q)) := by
  simp only [matrixTraceSize,hilbertSchmidtSq,radius,trace_color]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]

theorem matrix_metric {n : ℕ} {T : Tensor n} (h : Skew T) :
    size (project n T)=4*size T-2*matrixTraceSize T := by
  simp only [size_entries,trace_entries,proj_color,flavor_metric (skew_color h _ _),
    Finset.sum_sub_distrib,Finset.mul_sum]

end AdS4CFT3.D4VacuumMatrixFlavorMetric
#print axioms AdS4CFT3.D4VacuumMatrixFlavorMetric.matrix_metric
