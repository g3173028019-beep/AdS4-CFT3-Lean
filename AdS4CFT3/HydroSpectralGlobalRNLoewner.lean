import AdS4CFT3.HydroSpectralGlobalRNSpectralSeparation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Strict Loewner matrices of arbitrarily high rank for the charged spectrum

For every nonzero physical source, arbitrarily many distinct Euclidean
frequencies resolve independent continuum directions. The result is exact,
not a statement that a low-rank approximation on a finite numerical
frequency grid must be inaccurate. The off-diagonal entries are measured
divided differences; the diagonal is their canonical coincident kernel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def loewner {ι : Type*} {a : ℝ} (ha : a<3) (ν : ℝ) (v : Source) (q : ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ := fun i j=>gramKernel ha ν v v q (x i) (x j)

theorem loewner_symmetry {ι : Type*} {a : ℝ} (ha : a<3) (ν : ℝ) (v : Source) (q : ℝ) (x : ι → ℝ) :
    (loewner ha ν v q x).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j
  change gramKernel ha ν v v q (x j) (x i)=gramKernel ha ν v v q (x i) (x j)
  unfold gramKernel; congr 1; apply integral_congr_ae; apply ae_of_all; intro ω; ring

theorem measured_gram {ι : Type*} [Fintype ι] {a ν q : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) {x : ι → ℝ} (xp : ∀i,0<x i) (v : Source) (c : ι → ℝ) :
    Integrable (fun ω:ℝ=>(profile x c ω)^2*staticSpectrum ha ν v v q ω) ∧
    (star c ⬝ᵥ (loewner ha ν v q x *ᵥ c))=
      (1/Real.pi)*∫ω:ℝ,(profile x c ω)^2*staticSpectrum ha ν v v q ω := by
  classical
  let S:=staticSpectrum ha ν v v q
  let F:=fun i j (ω:ℝ)=>(c i*c j)*((lorentzVertex (x i) ω*lorentzVertex (x j) ω)*S ω)
  have it (i j:ι) : Integrable (F i j) :=
    (vertex_times_integrable ap ha qn vn (xp i) (xp j) v v).const_mul (c i*c j)
  have E (ω:ℝ) : (∑i,∑j,F i j ω)=(profile x c ω)^2*S ω := by
    unfold profile; rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; unfold F; ring
  have I (i:ι) : Integrable (fun ω:ℝ=>∑j,F i j ω) :=
    integrable_finsetSum _ (fun j _=>it i j)
  have total : Integrable (fun ω:ℝ=>∑i,∑j,F i j ω) := integrable_finsetSum _ (fun i _=>I i)
  refine ⟨total.congr (ae_of_all _ E),?_⟩
  rw [←integral_congr_ae (ae_of_all _ E),integral_finsetSum _ (fun i _=>I i)]
  simp_rw [integral_finsetSum _ (fun j _=>it _ j)]
  unfold Matrix.mulVec dotProduct loewner gramKernel
  simp only [Pi.star_apply,star_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold F; rw [integral_const_mul]; ring

theorem loewner_positive {ι : Type*} [Fintype ι] {a ν q : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) {x : ι → ℝ} (xp : ∀i,0<x i) (inj : Function.Injective x)
    (v : Source) (nz : v≠0) : (loewner ha ν v q x).PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (loewner_symmetry ..)
  intro c cN
  obtain ⟨I,E⟩:=measured_gram ap ha qn vn xp v c
  rw [E]; apply mul_pos (one_div_pos.mpr Real.pi_pos)
  have strict:=spectral_strict_ae ap ha qn vn v nz
  have p : 0≤ᵐ[volume] (fun ω:ℝ=>profile x c ω^2*staticSpectrum ha ν v v q ω) :=
    strict.mono fun _ h=>mul_nonneg (sq_nonneg _) h.le
  apply (integral_nonneg_of_ae p).lt_of_ne
  intro zero
  have an:=(integral_eq_zero_iff_of_nonneg_ae p I).mp zero.symm
  have nc:∃i,c i≠0 := by by_contra! neg; exact cN (funext neg)
  apply profile_not_ae_zero xp inj nc
  filter_upwards [an,strict] with ω z sp
  exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp z).resolve_right sp.ne')

theorem loewner_determinant {ι : Type*} [Fintype ι] [DecidableEq ι] {a ν q : ℝ}
    (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) {x : ι → ℝ} (xp : ∀i,0<x i)
    (inj : Function.Injective x) (v : Source) (nz : v≠0) :
    0<(loewner ha ν v q x).det :=
  (loewner_positive ap ha qn vn xp inj v nz).det_pos

/-- No exact factorization through fewer independent frequency channels
is possible for this data matrix. The factors need not be positive
and need not be transposes of each other. -/
theorem no_lower_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {a ν q : ℝ}
    (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) {x : ι → ℝ} (xp : ∀i,0<x i)
    (inj : Function.Injective x) (v : Source) (nz : v≠0) (short : Fintype.card κ<Fintype.card ι)
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) : loewner ha ν v q x≠A*B := by
  have full:=Matrix.rank_of_isUnit (loewner ha ν v q x) (loewner_positive ap ha qn vn xp inj v nz).isUnit
  intro e
  rw [e] at full
  have upper:=(Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  exact (not_le_of_gt short) (full ▸ upper)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
