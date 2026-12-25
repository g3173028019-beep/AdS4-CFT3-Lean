import AdS4CFT3.OneLoopProducts
import AdS4CFT3.OneLoopZeta
import AdS4CFT3.OscillatoryPermutation
/-! # The normalized round-sphere one-loop factors in the ABJM integral
For prescribed chiral and vector mode multiplicities this file proves the
pointwise emergence of the original matrix-model sinh/cosh ratio from raw
finite mode determinants. Absolute constants use spectral zeta at mass zero;
mass dependence uses ordinary limits of finite determinant ratios.
-/
noncomputable section
namespace AdS4CFT3.OneLoop
open Filter AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory
open scoped Topology
/-- Conjugate pair of R=1/2 chirals, shell n=j+1 of the S³ determinant.
The two factors at +iu and −iu have already been multiplied over ℂ. -/
def chiralShell (u : ℝ) (j : ℕ) : ℝ :=
  ((((j:ℝ)+1+1/2)^2+u^2)/(((j:ℝ)+1-1/2)^2+u^2))^(j+1)
def chiralCut (u : ℝ) (M : ℕ) : ℝ := ∏ j ∈ Finset.range M,chiralShell u j
/-- n-th vector/ghost shell before cancellation, for the square of the
root determinant as in KWY (3.26): numerator n+1; denominator n−1. -/
def vectorShellSq (u : ℝ) (j : ℕ) : ℝ :=
  ((((j:ℝ)+1)^2+u^2)^(j+2))/((((j:ℝ)+1)^2+u^2)^j)
def vectorCut (u : ℝ) (M : ℕ) : ℝ := ∏ j ∈ Finset.range M,Real.sqrt (vectorShellSq u j)
def chiralReg (u : ℝ) (M : ℕ) : ℝ := chiralZero * (chiralCut u M/chiralCut 0 M)
def vectorWeylReg (u : ℝ) (M : ℕ) : ℝ := u*vectorZero*(vectorCut u M/vectorCut 0 M)

def chiralFactorC (z : ℂ) (j : ℕ) : ℂ :=
  (((j:ℂ)+1+1/2+z)/((j:ℂ)+1-1/2-z))^(j+1)
theorem chiral_shell_pair (u : ℝ) (j : ℕ) :
    chiralFactorC ((u:ℂ)*Complex.I) j * chiralFactorC (-((u:ℂ)*Complex.I)) j =
      (chiralShell u j:ℂ) := by
  unfold chiralFactorC
  unfold chiralShell;push_cast
  rw [←mul_pow,div_mul_div_comm]
  congr 2 <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem chiral_relative_eq (u : ℝ) (M : ℕ) :
    chiralCut u M/chiralCut 0 M=relativeChiral u M := by
  unfold chiralCut relativeChiral;rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro j _
  unfold chiralShell halfMode;rw [←div_pow];congr 1;push_cast
  have hhalf : (j:ℝ)+1-1/2=(j:ℝ)+1/2 := by ring
  rw [hhalf]
  have hl : 0<((j:ℝ)+1/2)^2 := by positivity
  have hr : 0<((j:ℝ)+1+1/2)^2 := by positivity
  field_simp;ring

theorem vector_shell_eval (u : ℝ) (j : ℕ) : Real.sqrt (vectorShellSq u j) = ((j:ℝ)+1)^2+u^2 := by
  let b := ((j:ℝ)+1)^2+u^2
  have hb : 0<b := by dsimp [b];positivity
  unfold vectorShellSq
  change Real.sqrt (b^(j+2)/b^j)=b
  rw [pow_add,mul_div_cancel_left₀ _ (pow_ne_zero _ hb.ne'), Real.sqrt_sq hb.le]
theorem vector_relative_eq (u : ℝ) (M : ℕ) :
    vectorCut u M/vectorCut 0 M=intProd u M := by
  unfold vectorCut intProd
  simp_rw [vector_shell_eval]
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro j _
  unfold intMode
  have hp : (j:ℝ)+1≠0 := by positivity
  field_simp <;> ring
theorem chiral_normalized (u : ℝ) :
    Tendsto (chiralReg u) atTop (𝓝 ((2*Real.cosh (Real.pi*u))⁻¹)) := by
  have h := (relative_chiral_limit u).const_mul (1/2:ℝ)
  simp_rw [funext (fun M => show chiralReg u M=(1/2:ℝ)*relativeChiral u M by
    rw [chiralReg,chiralZero_eq,chiral_relative_eq])]
  convert h using 2 <;> ring
theorem vector_weyl_normalized (u : ℝ) :
    Tendsto (vectorWeylReg u) atTop (𝓝 (2*Real.sinh (Real.pi*u))) := by
  have h := (vector_product u).const_mul 2
  convert h using 1
  funext M;rw [vectorWeylReg,vectorZero_eq,vector_relative_eq];ring

def chiralEigen (x : ℝ) (M : ℕ) := chiralReg (x/(2*Real.pi)) M
def rootEigen (x : ℝ) (M : ℕ) := vectorWeylReg (x/(2*Real.pi)) M
theorem chiral_eigen_limit (x : ℝ) : Tendsto (chiralEigen x) atTop (𝓝 (boltz x)) := by
  have h := chiral_normalized (x/(2*Real.pi))
  rwa [show Real.pi*(x/(2*Real.pi))=x/2 by field_simp] at h
theorem root_eigen_limit (x : ℝ) :
    Tendsto (rootEigen x) atTop (𝓝 (2*Real.sinh (x/2))) := by
  have h := vector_weyl_normalized (x/(2*Real.pi))
  rwa [show Real.pi*(x/(2*Real.pi))=x/2 by field_simp] at h
/-- Full product at mode cutoff M, for two U(n) vectors and two conjugate
bifundamental pairs. Signs of positive roots disappear because the two root
orientations produce the square. -/
def abjmModeDensity {n : ℕ} (z : DVec n) (M : ℕ) : ℝ :=
  (pairProd (fun i j => rootEigen (z.1 j-z.1 i) M) *
   pairProd (fun i j => rootEigen (z.2 j-z.2 i) M) *
   ∏i,∏j,chiralEigen (z.1 i-z.2 j) M)^2
theorem abjm_density_limit {n : ℕ} (z : DVec n) :
    Tendsto (abjmModeDensity z) atTop (𝓝 ((hyperRatio z.1 z.2)^2)) := by
  unfold abjmModeDensity hyperRatio pairProd
  apply Filter.Tendsto.pow
  apply Filter.Tendsto.mul
  · apply Filter.Tendsto.mul
    · apply tendsto_finsetProd;intro i _;apply tendsto_finsetProd;intro j _;exact root_eigen_limit _
    · apply tendsto_finsetProd;intro i _;apply tendsto_finsetProd;intro j _;exact root_eigen_limit _
  · apply tendsto_finsetProd;intro i _;apply tendsto_finsetProd;intro j _;exact chiral_eigen_limit _
#print axioms abjm_density_limit
end AdS4CFT3.OneLoop
