import AdS4CFT3.D4FluxActualCartanSpinCoefficientProjection

/-! # Full Cartan projector commutes with true null first-order Clifford operators

The actual degree-lowering Dirac coefficient transitions and
dual-normal multiplication transitions preserve the complete
four-vector of doubled plane weights, term by term whenever
their actual Fock Clifford coefficient is active. Thus the
actual four-weight finite coefficient filter commutes with
both differential maps for arbitrary polynomial fields.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanSpinProjectionDirac
open D4FluxActualCartanSpinCoefficientProjection (spinProject spin_project_coeff spinWeightVector)
open D4FluxActualSpinPlanePolynomialCharge (totalPlane2 plane_weight_add dual_plane_weight)
open D4FluxActualFockPlaneWeights (plane_step)
open D4FluxRaritaHopfNullClifford (dual coefficient coefficient_zero active)
open D4FluxRaritaHopfPolynomialCharge (nullSlash coeff_dirac)
open D4FluxRaritaHopfPolynomialDirac (nullD)
open D4FluxRaritaHopfPolynomialProjection (coeff_slash)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem dirac_weight_vector (c:Bool) (s:Ket) (i:Axis) (e:Axis→₀ℕ) (H:active c i s=true):
    spinWeightVector (!c) (flip i s) (e+Finsupp.single i 1)=spinWeightVector c s e:=by
  funext a
  unfold spinWeightVector totalPlane2
  rw [plane_weight_add,plane_step c s i a H]
  ring

theorem slash_weight_vector (c:Bool) (s:Ket) (i:Axis) (e:Axis→₀ℕ)
    (H:active c (dual i) s=true) (N:e i≠0):
    spinWeightVector (!c) (flip (dual i) s) (e-Finsupp.single i 1)=spinWeightVector c s e:=by
  have E:(e-Finsupp.single i 1)+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel N
  funext a
  unfold spinWeightVector totalPlane2
  conv_rhs=>rw [←E,plane_weight_add,plane_step c s (dual i) a H,dual_plane_weight]
  ring

theorem true_null_D_project (q:Fin 4→ℤ) (f:F):
    nullD (spinProject q f)=spinProject q (nullD f):=by
  funext c s
  ext e
  rw [spin_project_coeff,coeff_dirac,coeff_dirac]
  rw [show (if spinWeightVector c s e=q then
      ∑i:Axis,(coefficient c i s:ℂ)*((f (!c) (flip i s)).coeff (e+Finsupp.single i 1)*(e i+1:ℂ)) else 0)=
      ∑i:Axis,if spinWeightVector c s e=q then
        (coefficient c i s:ℂ)*((f (!c) (flip i s)).coeff (e+Finsupp.single i 1)*(e i+1:ℂ)) else 0 by
        by_cases E:spinWeightVector c s e=q <;>simp [E]]
  apply Finset.sum_congr rfl
  intro i _
  rw [spin_project_coeff]
  cases H:active c i s
  · simp [coefficient_zero H]
  · rw [dirac_weight_vector c s i e H]
    split <;>simp_all

theorem true_null_slash_project (q:Fin 4→ℤ) (f:F):
    nullSlash (spinProject q f)=spinProject q (nullSlash f):=by
  classical
  funext c s
  ext e
  rw [spin_project_coeff,coeff_slash,coeff_slash]
  rw [show (if spinWeightVector c s e=q then ∑i:Axis,if i∈e.support then
      ((coefficient c (dual i) s:ℂ)/2)*((f (!c) (flip (dual i) s)).coeff (e-Finsupp.single i 1)) else 0
      else 0)=∑i:Axis,if spinWeightVector c s e=q then (if i∈e.support then
      ((coefficient c (dual i) s:ℂ)/2)*((f (!c) (flip (dual i) s)).coeff (e-Finsupp.single i 1)) else 0) else 0 by
      by_cases E:spinWeightVector c s e=q <;>simp [E]]
  apply Finset.sum_congr rfl
  intro i _
  by_cases J:i∈e.support
  · simp only [J,if_true,spin_project_coeff]
    cases A:active c (dual i) s
    · simp [coefficient_zero A]
    · rw [slash_weight_vector c s i e A (Finsupp.mem_support_iff.mp J)]
      split <;>simp_all
  · simp [J]

end D4FluxActualCartanSpinProjectionDirac
#print axioms AdS4CFT3.D4FluxActualCartanSpinProjectionDirac.true_null_D_project
#print axioms AdS4CFT3.D4FluxActualCartanSpinProjectionDirac.true_null_slash_project
