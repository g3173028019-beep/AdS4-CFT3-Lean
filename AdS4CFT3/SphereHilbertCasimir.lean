import AdS4CFT3.UniformRotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Angular measure, the actual rotations, and a uniform Banach derivative
prove that the geometric Casimir is symmetric on polynomial restrictions in
the true L² space. Real distinct eigenvalues are therefore orthogonal. -/
noncomputable section
namespace AdS4CFT3.SphereHilbertCasimir
open MvPolynomial SphereInvariance EuclideanRotations AngularCasimir UniformRotation MeasureTheory
open scoped InnerProductSpace

section Pair
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]
def cPair (f g : C(X,ℂ)) : ℂ := inner ℂ (ContinuousMap.toLp 2 μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g)

theorem cPair_integral (f g : C(X,ℂ)) : cPair μ f g=∫ x, inner ℂ (f x) (g x) ∂μ := by
  rw [cPair,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ f,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ g] with x hf hg
  rw [hf,hg]
end Pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev angular (ι : Type*) [Fintype ι] := (volume : Measure (V ι)).toSphere

def vector : P ι →ₗ[ℂ] Lp ℂ 2 (angular ι) :=
  (ContinuousMap.toLp 2 (angular ι) ℂ).toLinearMap.comp realPoly.toLinearMap

def pair (p q : P ι) := inner ℂ (vector p) (vector q)

theorem rotation_preserves_pair (i j : ι) (p q : P ι) (t : ℝ) :
    cPair (angular ι) (orbitPoly i j p t) (orbitPoly i j q t) = pair p q := by
  change _ = cPair (angular ι) (realPoly p) (realPoly q)
  rw [cPair_integral,cPair_integral,orbit_agrees,orbit_agrees]
  exact (angular_preserving (plane i j t)).integral_comp (onSphere (plane i j t)).measurableEmbedding
    (fun x => inner ℂ (realPoly p x) (realPoly q x))

theorem skew_rotation (i j : ι) (p q : P ι) :
    pair p (planeRotation i j q) + pair (planeRotation i j p) q = 0 := by
  let T := (ContinuousMap.toLp 2 (angular ι) ℂ : U ι →L[ℂ] Lp ℂ 2 (angular ι)).restrictScalars ℝ
  have h (f : P ι) : HasDerivAt (fun t => T (orbitPoly i j f t)) (vector (planeRotation i j f)) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt i j f)
  have hpq := (h p).inner ℂ (h q)
  have hc : (fun t => inner ℂ (T (orbitPoly i j p t)) (T (orbitPoly i j q t))) = fun _ : ℝ => pair p q :=
    funext (rotation_preserves_pair i j p q)
  rw [hc] at hpq
  have hT (f : P ι) : T (realPoly f)=vector f := rfl
  simpa only [orbit_zero,hT,pair] using hpq.unique (hasDerivAt_const (0:ℝ) (pair p q))

theorem squared_symmetric (i j : ι) (p q : P ι) :
    pair (planeRotation i j (planeRotation i j p)) q = pair p (planeRotation i j (planeRotation i j q)) := by
  linear_combination skew_rotation i j (planeRotation i j p) q - skew_rotation i j p (planeRotation i j q)

theorem casimir_symmetric (p q : P ι) : pair (sphereCasimir p) q = pair p (sphereCasimir q) := by
  have h (i j : ι) := squared_symmetric i j p q
  unfold sphereCasimir
  simp only [←smul_eq_C_mul,pair,map_neg,map_smul,map_sum,inner_neg_left,inner_neg_right,inner_smul_left,
    inner_smul_right,sum_inner,inner_sum]
  simp only [pair] at h
  simp [h];left;exact map_ofNat (starRingEnd ℂ) 2

theorem eigen_orthogonal (p q : P ι) (a b : ℝ) (hne : a≠b)
    (hp : sphereCasimir p=(a:ℂ) • p) (hq : sphereCasimir q=(b:ℂ) • q) : pair p q=0 := by
  have hh := casimir_symmetric p q
  rw [hp,hq] at hh
  simp only [pair,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  have he : ((a:ℂ)-(b:ℂ))*pair p q=0 := by unfold pair;linear_combination hh
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

end AdS4CFT3.SphereHilbertCasimir
#print axioms AdS4CFT3.SphereHilbertCasimir.eigen_orthogonal
