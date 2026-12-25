import AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge
import AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity

/-! # Actual full Cartan coefficient projector for Weyl polynomials

Filter the literal finite null polynomial coefficients of
each Fock component by its full quadruple of true doubled
weights. This is a genuine complex-linear projector onto
the four-character subspace, preserving homogeneous degree
and actual Weyl chirality. It acts on the original polynomial
fields, including states of arbitrary finite support.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanSpinCoefficientProjection
open D4FluxActualSpinPlanePolynomialCharge (TorusCharged totalPlane2)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaPolynomialGrades (hom)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def spinWeightVector (c:Bool) (s:Ket) (e:Axis→₀ℕ):Fin 4→ℤ:=fun a=>totalPlane2 a c s e

def filterSpin (q:Fin 4→ℤ) (f:F):F:=fun c s=>
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
    ((AddMonoidAlgebra.coeffLinearEquiv ℂ (f c s)).filter
      (fun e=>spinWeightVector c s e=q))

theorem filter_spin_coeff (q:Fin 4→ℤ) (f:F) (c:Bool) (s:Ket) (e:Axis→₀ℕ):
    (filterSpin q f c s).coeff e=if spinWeightVector c s e=q then (f c s).coeff e else 0:=by
  change (Finsupp.filter (fun e=>spinWeightVector c s e=q)
    (AddMonoidAlgebra.coeffLinearEquiv ℂ (f c s))) e=_
  rw [Finsupp.filter_apply]
  rfl

def spinProject (q:Fin 4→ℤ):F→ₗ[ℂ]F where
  toFun:=filterSpin q
  map_add' f g:=by
    funext c s
    ext e
    simp only [filter_spin_coeff,Pi.add_apply,MvPolynomial.coeff_add]
    split <;>ring
  map_smul' a f:=by
    funext c s
    ext e
    simp only [filter_spin_coeff,Pi.smul_apply,MvPolynomial.coeff_smul,smul_eq_mul,RingHom.id_apply]
    split <;>ring

theorem spin_project_coeff (q:Fin 4→ℤ) (f:F) (c:Bool) (s:Ket) (e:Axis→₀ℕ):
    (spinProject q f c s).coeff e=if spinWeightVector c s e=q then (f c s).coeff e else 0:=
  filter_spin_coeff q f c s e

theorem spin_project_charged (q:Fin 4→ℤ) (f:F):TorusCharged q (spinProject q f):=by
  intro a c s e N
  rw [spin_project_coeff] at N
  by_cases H:spinWeightVector c s e=q
  · exact congrFun H a
  · rw [if_neg H] at N
    exact False.elim (N rfl)

theorem spin_project_fixed {q:Fin 4→ℤ} {f:F} (H:TorusCharged q f):spinProject q f=f:=by
  funext c s
  ext e
  rw [spin_project_coeff]
  by_cases N:(f c s).coeff e=0
  · simp [N]
  · have W:spinWeightVector c s e=q:=funext fun a=>H a c s e N
    rw [if_pos W]

theorem spin_project_hom {n:ℕ} {f:F} (H:hom actual (n:ℂ) f) (q:Fin 4→ℤ):
    hom actual (n:ℂ) (spinProject q f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s e N
  have E:(f c s).coeff e≠0:=by
    intro Z
    rw [spin_project_coeff,Z] at N
    simp at N
  exact (actual_hom_iff _ _).mp H c s E

theorem spin_project_weyl {b:Bool} {f:F} (H:∀c:Bool,c≠b→∀s:Ket,f c s=0) (q:Fin 4→ℤ):
    ∀c:Bool,c≠b→∀s:Ket,spinProject q f c s=0:=by
  intro c C s
  ext e
  rw [spin_project_coeff,H c C s]
  simp

end D4FluxActualCartanSpinCoefficientProjection
#print axioms AdS4CFT3.D4FluxActualCartanSpinCoefficientProjection.spin_project_fixed
