import AdS4CFT3.D4VacuumClusterMatterProjectors

/-! # True blockwise Hessians on every enhanced/mixed finite-N stratum

The measurable quantity at coincident colors is a whole stack-to-stack
matrix block. For an arbitrary perturbation and without any generic-spectrum
hypothesis, the two opposite block readouts measure the sum of the actual
masses of all their bifundamental modes. The within-stack response vanishes
to quadratic order. This does not imply a flat quartic potential at a stack. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMixedStackResponse
open D4VacuumSpectralColorTags (Smear level momentL momentR)
open D4VacuumGaugeResolvedResponse (cut slopeTensor)
open D4VacuumClusterMatterProjectors (cluster)
open D4VacuumMatterVariation (Field size project raw tangent)
open D4VacuumFinitePotential (oneSide blockValue)
open D4VacuumColorBlocks (diagonalField block)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
def observable {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y:Field n):ℝ :=
  size (cut (cluster w i (momentL s Y)) (cluster w j (momentR s Y)) (project n (raw Y)))
theorem invariant {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) :
    D4VacuumEdgeTorus.Invariant (observable s w i j) := by
  intro p Y
  simp only [observable,D4VacuumSpectralColorTags.left_covariant,D4VacuumSpectralColorTags.right_covariant,
    D4VacuumClusterMatterProjectors.equivariant,D4VacuumBiunitaryHessian.raw_transforms,
    D4VacuumBiunitaryHessian.proj_transforms,D4VacuumGaugeResolvedResponse.cut_covariant,
    D4VacuumBiunitaryHessian.size_invariant]
def normalized {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) (t:ℝ):ℝ :=
  size (cut (cluster w i (momentL s (Y+t • Z))) (cluster w j (momentR s (Y+t • Z))) (slopeTensor Y Z t))
theorem double_root {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) {Y:Field n}
    (h:ABJM.normalizedPotential Y=0) (Z:Field n) :
    (fun t:ℝ=>observable s w i j (Y+t • Z))=fun t=>t^2*normalized s w i j Y Z t := by
  funext t;rw [observable,D4VacuumGaugeResolvedResponse.exact_tensor h,D4VacuumGaugeResolvedResponse.cut_smul,
    D4VacuumMatterVariation.size_smul];rfl
theorem smooth {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) :
    ContDiff ℝ 2 (normalized s w i j Y Z) :=
  D4VacuumGaugeResolvedResponse.smooth_channel Y Z
    (D4VacuumGaugeResolvedResponse.smooth_interpolant w i (D4VacuumGaugeResolvedResponse.smooth_momentL s Y Z) _)
    (D4VacuumGaugeResolvedResponse.smooth_interpolant w j (D4VacuumGaugeResolvedResponse.smooth_momentR s Y Z) _)

def selected {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (f:Fin n→Fin n→ℝ) :=
  ∑p,∑q,if w p=w i ∧ w q=w j then f p q else 0
theorem selected_sum {n : ℕ} {F:Type*} [Fintype F] (w:Fin n→ℂ) (i j:Fin n) (f:F→Fin n→Fin n→ℝ) :
    (∑a,selected w i j (f a))=selected w i j (fun p q=>∑a,f a p q) := by
  simp only [selected]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro q _
  by_cases e:w p=w i ∧ w q=w j <;> simp [e]

def score {n : ℕ} (s:Smear) (v:Fin n→V) (Z:Field n) (i j:Fin n) :=
  deriv (deriv (fun t:ℝ=>observable s (fun a=>level s (v a)) i j (diagonalField v+t • Z))) 0
theorem oriented_response {n : ℕ} (s:Smear) (v:Fin n→V) (Z:Field n) (i j:Fin n) :
    score s v Z i j=2*selected (fun k=>level s (v k)) i j (oneSide v Z) := by
  let w:=fun k=>level s (v k)
  change deriv (deriv (fun t:ℝ=>observable s w i j (diagonalField v+t • Z))) 0=_
  rw [double_root s w i j (Y:=diagonalField v) (ABJM.diagonal_vacuum v) Z,
    (D4VacuumActualHessian.second_of_double_root _ (smooth ..)).2]
  congr 1
  simp only [normalized,slopeTensor,zero_pow (by decide : 2≠0),zero_smul,add_zero,
    D4VacuumSpectralColorTags.left_diagonal,D4VacuumSpectralColorTags.right_diagonal]
  change size (cut (cluster w i (Matrix.diagonal w)) (cluster w j (Matrix.diagonal w)) _) = _
  rw [D4VacuumClusterMatterProjectors.reads_block]
  change (∑a,∑b,∑c,selected w i j (fun p q=>Complex.normSq (project n (tangent (diagonalField v) Z) a b c p q)))=_
  simp only [selected_sum,D4VacuumFinitePotential.entry,w];rfl

theorem reversed {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (f:Fin n→Fin n→ℝ) :
    selected w j i f=selected w i j (fun p q=>f q p) := by
  unfold selected;rw [Finset.sum_comm];simp only [and_comm]
theorem selected_add {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (x y:Fin n→Fin n→ℝ) :
    selected w i j x+selected w i j y=selected w i j (fun p q=>x p q+y p q) := by
  simp only [selected,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  by_cases e:w p=w i ∧ w q=w j <;> simp [e]
theorem actual_pair {n : ℕ} (s:Smear) (v:Fin n→V) (Z:Field n) (i j:Fin n) :
    score s v Z i j+score s v Z j i=
      2*selected (fun k=>level s (v k)) i j (fun p q=>blockValue (v p) (v q) (block Z p q)) := by
  rw [oriented_response,oriented_response,←mul_add,reversed _ i j (oneSide v Z),selected_add]
  simp only [←D4VacuumFinitePotential.both_sides,D4VacuumFinitePotential.energy_value]

/-- Each stratum admits a calibration for which the selected block is
precisely a pair of aligned branes' entire stacks; if the two labels coincide,
the quadratic measurement is exactly zero for *every* matrix perturbation. -/
theorem collision_channel {n : ℕ} (v:Fin n→V) : ∃s:Smear,
    (∀i j,level s (v i)=level s (v j) ↔ gap (v i) (v j)=0) ∧
    ∀ (Z:Field n) i j,gap (v i) (v j)=0 → score s v Z i j+score s v Z j i=0 := by
  obtain ⟨s,cal⟩:=D4VacuumClusterMatterProjectors.calibrated v
  refine ⟨s,cal,?_⟩;intro Z i j h
  rw [actual_pair];suffices selected (fun k=>level s (v k)) i j (fun p q=>blockValue (v p) (v q) (block Z p q))=0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero;intro p _;apply Finset.sum_eq_zero;intro q _
  split
  · rename_i e
    have z:gap (v p) (v q)=0:=(cal p q).mp (e.1.trans (((cal i j).mpr h).trans e.2.symm))
    simp [blockValue,z]
  · rfl

end AdS4CFT3.D4VacuumMixedStackResponse
#print axioms AdS4CFT3.D4VacuumMixedStackResponse.actual_pair
#print axioms AdS4CFT3.D4VacuumMixedStackResponse.collision_channel
