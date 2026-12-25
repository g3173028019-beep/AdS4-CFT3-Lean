/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exact finite-rank ABJM Fermi-gas minors
The general-purpose double-alternant lemma is an attributed excerpt from
cslib-community/cslib-frontier, commit a686f20184f71f1e23d446e523e9ed6a4a21b84c,
`CslibFrontier/Foundations/LinearAlgebra/Matrix/TotalPositivity/Families.lean`.
Only imports, namespace, exposure annotation, and local scope were adapted.
The source notice above and the accompanying license in `notes/LICENSE-cslib-frontier.txt`
apply to this excerpt. The ABJM specialization and analysis follow separately.
See Mariño–Putrov, arXiv:1110.4066, §3.1, equations (3.1)–(3.5).
-/
noncomputable section
open scoped BigOperators
namespace AdS4CFT3.QuantumGas.Cauchy

/-- Rectangular Cauchy matrix `(ordCauchyMatrix x y) i j = (x i + y j)⁻¹`. -/
def ordCauchyMatrix {K : Type*} [Field K] {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (x i + y j)⁻¹

private theorem prod_lt_pairs_succ {R : Type*} [CommRing R] {d : ℕ} (f : Fin (d + 1) → R) :
    ∏ r : Fin (d + 1), ∏ r' ∈ Finset.univ.filter (r < ·), (f r' - f r) =
      (∏ r' : Fin d, (f r'.succ - f 0)) *
        ∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (f r'.succ - f r.succ) := by
  rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter, Fin.prod_univ_succ, lt_irrefl, Fin.not_lt_zero, ↓reduceIte,
    Fin.succ_pos, Fin.succ_lt_succ_iff, one_mul]

/-- **Cauchy's double-alternant determinant formula** in fractional form over any field `K`:
the determinant of `(ordCauchyMatrix x y) r s = (x r + y s)⁻¹` equals the product of strictly
ordered row and column differences divided by `∏ r, ∏ s, (x r + y s)`. -/
theorem det_ordCauchyMatrix_div {K : Type*} [Field K] {d : ℕ} (x y : Fin d → K)
    (hxy : ∀ r s, x r + y s ≠ 0) :
    (ordCauchyMatrix x y).det =
      (∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (x r' - x r)) *
      (∏ s : Fin d, ∏ s' ∈ Finset.univ.filter (s < ·), (y s' - y s)) /
      ∏ r : Fin d, ∏ s : Fin d, (x r + y s) := by
  induction d with
  | zero =>
    simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one]
  | succ d ih =>
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := ordCauchyMatrix x y
    let N : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then -((x 0 + y 0) * (x 0 + y j)⁻¹) else 0
    have hU_det : (1 + N).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => by
        simp [N, ne_of_gt hij, ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)]]
      exact Finset.prod_eq_one fun i _ => by simp [N]
    have hMU (i j : Fin (d + 1)) : (M * (1 + N)) i j = M i j + M i 0 * N 0 j := by
      rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single 0 (fun k _ hk => by simp [N, hk]) (by simp)]
    have hA0s (s : Fin d) : (M * (1 + N)) 0 s.succ = 0 := by
      rw [hMU]
      simp only [M, N, ordCauchyMatrix, Matrix.of_apply, true_and, ne_eq, Fin.succ_ne_zero,
        not_false_eq_true, ↓reduceIte]
      field_simp [hxy 0 0, hxy 0 s.succ]
      ring
    have hdet_eq : M.det = (x 0 + y 0)⁻¹ * ((M * (1 + N)).submatrix Fin.succ Fin.succ).det := by
      rw [← mul_one M.det, ← hU_det, ← Matrix.det_mul, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun s _ => by rw [hA0s s, mul_zero, zero_mul], hMU]
      simp [M, N, ordCauchyMatrix]
    have hsub : (M * (1 + N)).submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun r => (x r.succ - x 0) / (x r.succ + y 0)) *
          ordCauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) *
          Matrix.diagonal (fun s => (y s.succ - y 0) / (x 0 + y s.succ)) := by
      ext r s
      rw [Matrix.submatrix_apply, hMU]
      simp only [M, N, Matrix.mul_diagonal, Matrix.diagonal_mul, ordCauchyMatrix, Matrix.of_apply,
        Function.comp_apply, true_and, ne_eq, Fin.succ_ne_zero, not_false_eq_true, ↓reduceIte]
      field_simp [hxy 0 0, hxy 0 s.succ, hxy r.succ 0, hxy r.succ s.succ]
      ring
    change M.det = _
    rw [hdet_eq, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun r s => hxy r.succ s.succ),
      prod_lt_pairs_succ x, prod_lt_pairs_succ y]
    simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib, Function.comp_apply,
      Finset.prod_div_distrib]
    have hdx : ∏ r : Fin d, (x r.succ + y 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => hxy r.succ 0
    have hdy : ∏ s : Fin d, (x 0 + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hxy 0 s.succ
    have hdxy : ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        Finset.prod_ne_zero_iff.mpr fun s _ => hxy r.succ s.succ
    field_simp [hxy 0 0]

end AdS4CFT3.QuantumGas.Cauchy

namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter
open scoped Topology

/-- Product over unordered pairs written with increasing labels, each pair exactly once. -/
def pairProd {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), f i j

private theorem pairProd_succ {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    pairProd f = (∏ j : Fin n, f 0 j.succ)*pairProd (fun i j : Fin n => f i.succ j.succ) := by
  unfold pairProd
  rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter, Fin.prod_univ_succ, lt_irrefl, Fin.not_lt_zero,
    ↓reduceIte, Fin.succ_pos, Fin.succ_lt_succ_iff, one_mul]

private theorem sum_denominator {n : ℕ} (a : Fin n → ℝ) :
    (∏ i, ∏ j, (a i+a j)) =
      (∏ i, 2*a i)*(pairProd (fun i j => a i+a j))^2 := by
  induction n with
  | zero => simp [pairProd]
  | succ n ih =>
    rw [pairProd_succ]
    simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]
    have hswap : (∏ i : Fin n, (a i.succ+a 0)) = ∏ i : Fin n, (a 0+a i.succ) := by
      congr 1; ext i; exact add_comm _ _
    rw [hswap, ih (fun i : Fin n => a i.succ)]
    simp only [Finset.prod_mul_distrib]
    ring

/-- Equal-node specialization of the licensed Cauchy formula, with independent diagonal weights. -/
theorem cauchy_weighted_det {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (Matrix.diagonal b * Cauchy.ordCauchyMatrix a a * Matrix.diagonal b).det =
      (∏ i, b i ^ 2 / (2*a i))*
      pairProd (fun i j => ((a j-a i)/(a i+a j))^2) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Cauchy.det_ordCauchyMatrix_div a a
    (fun i j => (add_pos (ha i) (ha j)).ne'), sum_denominator]
  simp only [pairProd, Finset.prod_div_distrib, div_pow, Finset.prod_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- One-particle multiplication factor `(2 cosh(x/2))⁻¹`. -/
def boltz (x : ℝ) : ℝ := (2 * Real.cosh (x/2))⁻¹
def weight (k : ℕ) (x : ℝ) : ℝ := boltz x/(4*Real.pi*k)

/-- Symmetric density kernel with respect to ordinary Lebesgue measure `dx`.
The whole prefactor, including the diagonal factor of two, is in `weight`. -/
def kernel (k : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt (weight k x)*Real.sqrt (weight k y)/(Real.cosh ((x-y)/(2*(k:ℝ))))

def minor {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ := (Matrix.of fun i j => kernel k (x i) (x j)).det

def reducedIntegrand {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, weight k (x i)) *
    pairProd (fun i j => Real.tanh ((x j-x i)/(2*(k:ℝ)))) ^ 2

private def node (k : ℕ) (x : ℝ) := Real.exp (x/(2*(k:ℝ)))

private theorem cosh_kernel (k : ℕ) (x y : ℝ) :
    (Real.cosh ((x-y)/(2*(k:ℝ))))⁻¹ =
      2*node k x*node k y/(node k x ^ 2+node k y ^ 2) := by
  unfold node
  rw [show (x-y)/(2*(k:ℝ)) = x/(2*k)-y/(2*k) by ring, Real.cosh_eq,
      neg_sub, Real.exp_sub, Real.exp_sub]
  have hx := Real.exp_pos (x/(2*k))
  have hy := Real.exp_pos (y/(2*k))
  field_simp

private theorem tanh_pair (k : ℕ) (x y : ℝ) :
    Real.tanh ((y-x)/(2*(k:ℝ))) =
      (node k y ^ 2-node k x ^ 2)/(node k x ^ 2+node k y ^ 2) := by
  unfold node
  rw [show (y-x)/(2*(k:ℝ)) = y/(2*k)-x/(2*k) by ring, Real.tanh_eq,
      neg_sub, Real.exp_sub, Real.exp_sub]
  have hx := Real.exp_pos (x/(2*k))
  have hy := Real.exp_pos (y/(2*k))
  field_simp
  ring

theorem weight_pos {k : ℕ} (hk : 0 < k) (x : ℝ) : 0 < weight k x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold weight boltz
  positivity

/-- Exact all-particle Fredholm minor identity. Colliding coordinates are allowed:
the equality, not a continuity argument on a generic stratum, handles their zeros. -/
theorem minor_eq_reduced {n k : ℕ} (hk : 0 < k) (x : Fin n → ℝ) :
    minor k x = reducedIntegrand k x := by
  let a : Fin n → ℝ := fun i => node k (x i)^2
  let b : Fin n → ℝ := fun i => Real.sqrt 2 * Real.sqrt (weight k (x i))*node k (x i)
  have ha (i : Fin n) : 0 < a i := by dsimp [a,node]; positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hmat : (Matrix.of fun i j => kernel k (x i) (x j)) =
      Matrix.diagonal b*Cauchy.ordCauchyMatrix a a*Matrix.diagonal b := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Cauchy.ordCauchyMatrix, Matrix.of_apply,
      kernel, a,b]
    rw [div_eq_mul_inv, cosh_kernel]
    linear_combination (Real.sqrt (weight k (x i))*Real.sqrt (weight k (x j))*node k (x i)*
      node k (x j)*(node k (x i)^2 + node k (x j)^2)⁻¹) * (-hs)
  have hw (i : Fin n) : b i ^ 2 / (2*a i) = weight k (x i) := by
    have ht : 0 < node k (x i) := Real.exp_pos _
    dsimp [a,b]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (weight_pos hk _).le]
    field_simp
  unfold minor reducedIntegrand
  rw [hmat, cauchy_weighted_det a b ha]
  simp_rw [hw, tanh_pair]
  simp only [a, pairProd, Finset.prod_pow]


private theorem boltz_primitive (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2*Real.arctan (Real.exp (y/2))) (boltz x) x := by
  convert (((Real.hasDerivAt_arctan _).comp x ((hasDerivAt_id x).div_const 2).exp).const_mul 2)
    using 1 <;> dsimp [boltz]
  rw [Real.cosh_eq, Real.exp_neg]
  have hp := Real.exp_pos (x/2)
  field_simp
  ring

theorem integral_boltz : (∫ x : ℝ, boltz x) = Real.pi := by
  have ht : Filter.Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hlim : Filter.Tendsto (fun x : ℝ => 2*Real.arctan (Real.exp (x/2))) atTop
      (𝓝 (2*(Real.pi/2))) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (Real.tendsto_exp_atTop.comp ht)).const_mul 2
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => boltz_primitive x)
    (fun x _ => by unfold boltz; positivity) hlim
  have habs : (fun t : ℝ => boltz |t|) = boltz := by
    funext t
    simp [boltz, show |t| / 2 = |t / 2| by simp [abs_div]]
  have heven := integral_comp_abs (f := boltz)
  rw [habs,hI] at heven
  simpa [Real.arctan_one] using heven.trans (by
    rw [zero_div,Real.exp_zero,Real.arctan_one]; ring)

theorem boltz_integrable : Integrable boltz := by
  by_contra h
  have := integral_undef h
  rw [integral_boltz] at this
  exact Real.pi_ne_zero this

theorem weight_integrable (k : ℕ) : Integrable (weight k) := boltz_integrable.div_const _
theorem integral_weight {k : ℕ} (hk : 0 < k) : (∫ x, weight k x) = 1/(4*(k:ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold weight
  rw [integral_div,integral_boltz]
  field_simp

private theorem pair_sq_bounds {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, |w i j| ≤ 1) : 0 ≤ (pairProd w)^2 ∧ (pairProd w)^2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold pairProd
  rw [← Finset.prod_pow]
  apply Finset.prod_le_one₀
  · intro i _; positivity
  · intro i _
    rw [← Finset.prod_pow]
    apply Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
    intro j _
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw i j) 2

theorem minor_bounds {k n : ℕ} (hk : 0 < k) (x : Fin n → ℝ) :
    0 ≤ minor k x ∧ minor k x ≤ ∏ i, weight k (x i) := by
  rw [minor_eq_reduced hk]
  unfold reducedIntegrand
  have hw := pair_sq_bounds (fun i j => Real.tanh ((x j-x i)/(2*(k:ℝ))))
    (fun i j => (Real.abs_tanh_lt_one _).le)
  have hp := Finset.prod_nonneg (s := Finset.univ) (fun (i : Fin n) _ => (weight_pos hk (x i)).le)
  exact ⟨mul_nonneg hp hw.1, mul_le_of_le_one_right hp hw.2⟩

theorem continuous_minor {k n : ℕ} (hk : 0 < k) :
    Continuous (minor (n := n) k) := by
  simp_rw [show minor (n:=n) k = reducedIntegrand k from funext (minor_eq_reduced hk)]
  unfold reducedIntegrand weight boltz pairProd
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intros; positivity)

theorem minor_integrable {k n : ℕ} (hk : 0 < k) : Integrable (minor (n := n) k) := by
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ i, weight k (x i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => volume) (fun _ => weight_integrable k)
  apply hprod.mono' (continuous_minor hk).aestronglyMeasurable
  exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (minor_bounds hk x).1]; exact (minor_bounds hk x).2

/-- Order-`N` coefficient of the Fredholm expansion, defined as a convergent integral. -/
def fredholmCoefficient (k n : ℕ) : ℝ := (∫ x : Fin n → ℝ, minor k x)/(n.factorial:ℝ)

/-- The reduced real ABJM matrix integral, not the original oscillatory localization integral. -/
def reducedPartition (k n : ℕ) : ℝ :=
  (∫ x : Fin n → ℝ, reducedIntegrand k x)/(n.factorial:ℝ)

/-- Exact finite-`N` identity of the Fredholm coefficient with the reduced matrix model. -/
theorem fredholm_eq_reduced {k : ℕ} (hk : 0 < k) (n : ℕ) :
    fredholmCoefficient k n = reducedPartition k n := by
  unfold fredholmCoefficient reducedPartition
  simp_rw [minor_eq_reduced hk]

theorem fredholm_bounds {k : ℕ} (hk : 0 < k) (n : ℕ) :
    0 ≤ fredholmCoefficient k n ∧
      fredholmCoefficient k n ≤ (1/(4*(k:ℝ)))^n/(n.factorial:ℝ) := by
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ i, weight k (x i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => volume) (fun _ => weight_integrable k)
  have hle := integral_mono (minor_integrable hk) hprod (fun x => (minor_bounds hk x).2)
  rw [integral_fintype_prod_volume_eq_pow,integral_weight hk,Fintype.card_fin] at hle
  exact ⟨div_nonneg (integral_nonneg (fun x => (minor_bounds hk x).1)) (by positivity),
    div_le_div_of_nonneg_right hle (by positivity)⟩

/-- Exact normalization for one particle, valid at every positive integer level. -/
theorem fredholm_one {k : ℕ} (hk : 0 < k) : fredholmCoefficient k 1 = 1/(4*(k:ℝ)) := by
  rw [fredholm_eq_reduced hk]
  unfold reducedPartition
  have h1 : reducedIntegrand (n:=1) k = (fun x : Fin 1 → ℝ => ∏ i, weight k (x i)) := by
    funext x; simp [reducedIntegrand,pairProd, Subsingleton.elim (_ : Fin 1) 0]
  rw [h1,integral_fintype_prod_volume_eq_pow,integral_weight hk]
  norm_num

#print axioms minor_eq_reduced
#print axioms fredholm_bounds
#print axioms fredholm_one

end AdS4CFT3.QuantumGas
