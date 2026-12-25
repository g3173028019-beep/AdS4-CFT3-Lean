import AdS4CFT3.MellinKOneClosedSpinWeights
import AdS4CFT3.MellinKOneEinsteinOddMeasurement
import AdS4CFT3.MellinLegendre
/-!
# Identify the positive spin product with the actual odd KK projector

Attach the pre-existing, exact shifted-Legendre contiguous relation to
the half-power Euler inversion. This evaluates each independent odd
Einstein KK correction using a four-term positive rational sum. It is
not a fit to the two v3 tabulated spins, nor an extrapolation of the
finite all-charge tree triangle to higher twists.
-/
namespace AdS4CFT3.MellinKOneSpinProductDictionary
open Finset Real
open MellinKOneClosedSpinWeights (MellinLaw halfRow weight projected)
open MellinOddKKHalfSpinProjection (leg angularW shadow)
open MellinLegendre (S S_exp A)
open MellinKOneEinsteinOddSource (coeff common)
open MellinKOneEinsteinOddMeasurement (shift delta)
open MellinKOneOddMixedSpectrum (longNorm)
noncomputable section

theorem certified : MellinLaw S:=by
  constructor
  · intro c _;norm_num [S_exp,A]
  · exact fun _ hc n=>MellinLegendre.recur hc n

theorem half_matrix (n m:ℕ):angularW n m=halfRow S n m:=by
  rw [halfRow,S_exp,mul_sum]
  unfold angularW
  apply sum_congr rfl;intro k _
  change ((-1:ℚ)^m*leg n k)/(3*(2*((k:ℚ)+m)+1))=
    ((-1:ℚ)^m/6)*(leg n k/((k:ℚ)+(m+1/2)))
  field_simp (disch:=positivity) <;> ring

theorem closed_weights (n m:ℕ) (reg:m≤n):angularW n m=weight n m:=
  (half_matrix n m).trans (MellinKOneClosedSpinWeights.closed certified n m reg)

theorem measured {d n:ℕ} (q:Fin d→ℚ) (reg:d≤n):shadow n q=projected n q:=
  MellinKOneClosedSpinWeights.reduce certified q reg (fun _=>half_matrix _ _)

def treeOdd (j:ℕ):ℚ:=longNorm j*projected (j+2) coeff/48

theorem einstein (j:ℕ) (regular:2≤j):delta j=treeOdd j:=by
  rw [delta,treeOdd,measured _ (by omega:4≤j+2)]

theorem charge_correction (j:ℕ) (regular:2≤j) (norm:ℝ):
    shift j norm=norm*(treeOdd j:ℝ)/π^2:=by
  rw [MellinKOneEinsteinOddMeasurement.signed_shift j regular,einstein j regular]

/-- The two reported anomalous dimensions do not enter the
factorized spin projection. Higher even spins use the same cut. -/
theorem actual_coefficients:
    treeOdd 2= -245529312/1105 ∧ treeOdd 4= -52711984/2261 ∧
    treeOdd 6= -944898352/115115 ∧ treeOdd 8= -187716988256/47586825 ∧
    treeOdd 10= -645503316000/290667377:=by decide +kernel
#print axioms charge_correction
end
end AdS4CFT3.MellinKOneSpinProductDictionary
