import AdS4CFT3.D4VacuumEnhancedCommutators
import AdS4CFT3.D4VacuumMatrixFlavorMetric

/-! # Complete off-shell quartic action on a coincident occupied stack

Resolve each surviving flavor component, including the trace moment
map. This retains off-shell magnitudes, not just flatness equations:
a trace subtraction has coefficient −2 and cannot be dropped while
passing from the bracket to the physical normalized polynomial.
The cross terms between the three normality commutators are present
at arbitrary color rank. -/
noncomputable section
namespace AdS4CFT3.D4VacuumEnhancedQuarticAction
open Matrix
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Field Tensor tangent size)
open D4VacuumEnhancedCommutators (axis comm)
open D4VacuumFlatDirectionOrders (quartic)
open D4VacuumMatrixFlavorMetric (matrixTraceSize)
abbrev J:=Fin 3
def hol {n : ℕ} (Z : Field n) (a b : J) :=comm (Z a.succ) (Z b.succ)
def mixed {n : ℕ} (Z : Field n) (a b : J) :=comm (star (Z a.succ)) (Z b.succ)
def rad {n : ℕ} (Z : Field n) (a : J) :=comm (Z 0+star (Z 0)) (Z a.succ)
def moment {n : ℕ} (Z : Field n) := ∑ a:J,mixed Z a a

theorem hs_neg {n : ℕ} (A : ColorMatrix n) : hilbertSchmidtSq (-A)=hilbertSchmidtSq A := by
  simp [hilbertSchmidtSq]
theorem hs_zero {n : ℕ} : hilbertSchmidtSq (0:ColorMatrix n)=0 := by simp [hilbertSchmidtSq]
abbrev T {n : ℕ} (Z : Field n) := tangent Z (axis n)

theorem longitudinal {n : ℕ} (Z : Field n) (a:J) : T Z 0 0 a.succ=rad Z a :=
  D4VacuumEnhancedCommutators.along_longitudinal Z a.succ_ne_zero
theorem off_transverse {n : ℕ} (Z : Field n) (a b:J) : T Z 0 a.succ b.succ=hol Z a b :=
  D4VacuumEnhancedCommutators.along_holomorphic Z a.succ_ne_zero b.succ_ne_zero
theorem anti_mixed {n : ℕ} (Z : Field n) (a b:J) : T Z a.succ 0 b.succ=mixed Z a b :=
  D4VacuumEnhancedCommutators.along_mixed Z a.succ_ne_zero b.succ_ne_zero
theorem zero_zero {n : ℕ} (Z : Field n) (k:Fin 4) : T Z k 0 0=0 := by
  simp [T,tangent,axis,ABJM.threeBracket]
theorem no_all {n : ℕ} (Z : Field n) (a b c:J) : T Z a.succ b.succ c.succ=0 := by
  simp [T,tangent,axis,ABJM.threeBracket]
theorem dark {n : ℕ} (Z : Field n) (a:J) : T Z 0 a.succ 0= -rad Z a :=
  (D4VacuumEnhancedCommutators.skew _ _ _ _ _).trans (congrArg Neg.neg (longitudinal Z a))
theorem reverse_mixed {n : ℕ} (Z : Field n) (a b:J) : T Z a.succ b.succ 0= -mixed Z a b :=
  (D4VacuumEnhancedCommutators.skew _ _ _ _ _).trans (congrArg Neg.neg (anti_mixed Z a b))

theorem four {G : Type*} [AddCommMonoid G] (f : Fin 4→G) : (∑ i,f i)=f 0+∑ a:J,f a.succ :=
  Fin.sum_univ_succ f

theorem trace_zero {n : ℕ} (Z : Field n) : D4VacuumMatterVariation.trace (T Z) 0= -moment Z := by
  rw [D4VacuumMatterVariation.trace,four]
  simp only [zero_zero,reverse_mixed,Finset.sum_neg_distrib,zero_add,moment]

theorem trace_transverse {n : ℕ} (Z : Field n) (a:J) : D4VacuumMatterVariation.trace (T Z) a.succ=rad Z a := by
  rw [D4VacuumMatterVariation.trace,four]
  simp only [longitudinal,no_all,Finset.sum_const_zero,add_zero]

def holEnergy {n : ℕ} (Z : Field n) := ∑ a,∑ b,hilbertSchmidtSq (hol Z a b)
def mixedEnergy {n : ℕ} (Z : Field n) := ∑ a,∑ b,hilbertSchmidtSq (mixed Z a b)
def radialEnergy {n : ℕ} (Z : Field n) := ∑ a,hilbertSchmidtSq (rad Z a)

theorem trace_energy {n : ℕ} (Z : Field n) :
    matrixTraceSize (T Z)=hilbertSchmidtSq (moment Z)+radialEnergy Z := by
  rw [matrixTraceSize,four];simp only [trace_zero,trace_transverse,hs_neg,radialEnergy]

theorem raw_energy {n : ℕ} (Z : Field n) :
    size (T Z)=holEnergy Z+2*radialEnergy Z+2*mixedEnergy Z := by
  simp only [size,four,zero_zero,no_all,longitudinal,off_transverse,anti_mixed,dark,reverse_mixed,
    hs_neg,hs_zero,Finset.sum_const_zero,add_zero,zero_add,Finset.sum_add_distrib,
    holEnergy,mixedEnergy,radialEnergy]
  ring

theorem off_shell {n : ℕ} (Z : Field n) :
    quartic (axis n) Z=4*holEnergy Z+8*mixedEnergy Z+6*radialEnergy Z-
      2*hilbertSchmidtSq (moment Z) := by
  have alt:D4VacuumMatrixFlavorMetric.Skew (T Z):=D4VacuumEnhancedCommutators.skew _ _
  rw [quartic,D4VacuumFlatDirectionOrders.secondTensor,
    D4VacuumMatrixFlavorMetric.matrix_metric alt,raw_energy,trace_energy];ring

end AdS4CFT3.D4VacuumEnhancedQuarticAction
#print axioms AdS4CFT3.D4VacuumEnhancedQuarticAction.off_shell
