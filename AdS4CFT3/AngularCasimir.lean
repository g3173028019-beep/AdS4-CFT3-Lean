import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic

/-!
# Dimension-independent polynomial angular Casimir
Generalizes the independent eight-real-dimensional Casimir derivation in
ABJM.lean to arbitrary finite Euclidean coordinates. No spherical eigenvalue
is supplied as a premise. The Casimir is the negative sum of squares of
actual ambient rotation generators, restricted to homogeneous harmonic
polynomials.
-/
namespace AdS4CFT3.AngularCasimir
open MvPolynomial
open scoped BigOperators
noncomputable section

abbrev P (ι : Type*) := MvPolynomial ι ℂ

def flatLaplacian {ι : Type*} [Fintype ι] (p : P ι) : P ι :=
  ∑ j : ι, pderiv j (pderiv j p)

def planeRotation {ι : Type*} (i j : ι) (p : P ι) : P ι :=
    X i * pderiv j p - X j * pderiv i p

def sphereCasimir {ι : Type*} [Fintype ι] (p : P ι) : P ι :=
    -(C (1/2 : ℂ) * ∑ i : ι, ∑ j : ι, planeRotation i j (planeRotation i j p))

theorem sum_div_rotation {ι : Type*} [Fintype ι] (i : ι) (p : P ι) :
    (∑ j : ι, pderiv j (planeRotation i j p)) =
      pderiv i p + X i * flatLaplacian p -
        ((Fintype.card ι : P ι) * pderiv i p +
          ∑ j : ι, X j * pderiv j (pderiv i p)) := by
  classical
  simp only [planeRotation, map_sub, pderiv_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, pderiv_X_self, one_mul]
  simp [pderiv_X, Pi.single_apply, ite_mul, Finset.sum_ite_eq, flatLaplacian,
    Finset.mul_sum, nsmul_eq_mul]

theorem sphereCasimir_harmonic_homogeneous {ι : Type*} [Fintype ι]
    (d : ℕ) (p : P ι) (hh : flatLaplacian p = 0) (hd : p.IsHomogeneous d) :
    sphereCasimir p =
      (d : P ι) * ((d : P ι) + (Fintype.card ι : P ι) - 2) * p := by
  classical
  cases d with
  | zero =>
    have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr hd)
    rw [h0]
    simp [sphereCasimir, planeRotation]
  | succ d =>
    let T (i j : ι) := X i * pderiv j (planeRotation i j p)
    have hs (i j : ι) : planeRotation i j (planeRotation i j p) = T i j + T j i := by
      have hj : planeRotation j i p = -planeRotation i j p := by simp [planeRotation]
      change _ - _ = _ + X j * pderiv i (planeRotation j i p)
      rw [hj, map_neg, mul_neg, sub_eq_add_neg]
    have row (i : ι) :
        (∑ j : ι, T i j) = -((d : P ι) + (Fintype.card ι : P ι) - 1) *
          (X i * pderiv i p) := by
      have hd' : (pderiv i p).IsHomogeneous d := hd.pderiv
      change (∑ j : ι, X i * pderiv j (planeRotation i j p)) = _
      rw [← Finset.mul_sum, sum_div_rotation, hh, hd'.sum_X_mul_pderiv, nsmul_eq_mul]
      ring
    have all : (∑ i : ι, ∑ j : ι, T i j) =
        -((d : P ι) + (Fintype.card ι : P ι) - 1) * ((d+1 : ℕ) : P ι) * p := by
      simp_rw [row]
      rw [← Finset.mul_sum, hd.sum_X_mul_pderiv, nsmul_eq_mul]
      push_cast
      ring
    have both : (∑ i : ι, ∑ j : ι, planeRotation i j (planeRotation i j p)) =
        (∑ i : ι, ∑ j : ι, T i j) + (∑ i : ι, ∑ j : ι, T i j) := by
      simp_rw [hs, Finset.sum_add_distrib]
      exact congrArg (_ + ·) Finset.sum_comm
    rw [sphereCasimir, both, all]
    push_cast
    have half : (2 : P ι) * C (1/2 : ℂ) = 1 := by
      rw [← show C (2 : ℂ) = (2 : P ι) from map_ofNat _ _, ← map_mul]
      norm_num
    linear_combination ((d : P ι)+(Fintype.card ι : P ι)-1)*((d : P ι)+1)*p * half

end
end AdS4CFT3.AngularCasimir
#print axioms AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous
