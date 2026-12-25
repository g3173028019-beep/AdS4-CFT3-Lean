import AdS4CFT3.D4FluxActualNullScalarCartanLaplacian

/-! # Actual independent-plane coefficient projection commutes with null trace

Filter the true finite support of a polynomial by its full
four-integer orbital weight. The resulting actual linear map
preserves homogeneous degree and commutes with every true
paired null derivative. It is the identity exactly on the
corresponding coefficient subspace. This provides the genuine
projection needed to restrict Laplacian surjectivity before
computing the exact refined scalar multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullScalarCartanProjection
open D4FluxActualNullScalarCartanLaplacian (traceNull traceNull_apply paired_plane_weight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxRaritaHopfNullClifford (dual)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def orbitWeight (e:Axis→₀ℕ):Fin 4→ℤ:=fun a=>planeMonWeight a e

def ScalarWeightSupport (q:Fin 4→ℤ) (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0 → orbitWeight e=q

def coefficientFilter (q:Fin 4→ℤ) (f:P):P:=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
    ((AddMonoidAlgebra.coeffLinearEquiv ℂ f).filter (fun e=>orbitWeight e=q))

theorem filter_coeff (q:Fin 4→ℤ) (f:P) (e:Axis→₀ℕ):
    (coefficientFilter q f).coeff e=if orbitWeight e=q then f.coeff e else 0:=by
  change (Finsupp.filter (fun e=>orbitWeight e=q) (AddMonoidAlgebra.coeffLinearEquiv ℂ f)) e=_
  rw [Finsupp.filter_apply]
  rfl

def projectCartan (q:Fin 4→ℤ):P→ₗ[ℂ]P where
  toFun:=coefficientFilter q
  map_add' f g:=by
    ext e
    simp only [filter_coeff,MvPolynomial.coeff_add]
    split <;>ring
  map_smul' a f:=by
    ext e
    simp only [filter_coeff,MvPolynomial.coeff_smul,smul_eq_mul,RingHom.id_apply]
    split <;>ring

theorem project_coeff (q:Fin 4→ℤ) (f:P) (e:Axis→₀ℕ):
    (projectCartan q f).coeff e=if orbitWeight e=q then f.coeff e else 0:=filter_coeff q f e

theorem project_weight (q:Fin 4→ℤ) (f:P):ScalarWeightSupport q (projectCartan q f):=by
  intro e H
  rw [project_coeff] at H
  by_contra E
  rw [if_neg E] at H
  exact H rfl

theorem project_same {q:Fin 4→ℤ} {f:P} (H:ScalarWeightSupport q f):projectCartan q f=f:=by
  ext e
  rw [project_coeff]
  by_cases E:orbitWeight e=q
  · rw [if_pos E]
  · have Z:f.coeff e=0:=by by_contra N;exact E (H e N)
    rw [if_neg E,Z]

theorem project_hom {n:ℕ} {f:P} (H:f.IsHomogeneous n) (q:Fin 4→ℤ):
    (projectCartan q f).IsHomogeneous n:=by
  intro e E
  have nz:f.coeff e≠0:=by
    by_contra Z
    have HN:((projectCartan q f).coeff e)≠0:=E
    rw [project_coeff,Z] at HN
    simp at HN
  exact H nz

theorem paired_orbit_weight (i:Axis) (e:Axis→₀ℕ):
    orbitWeight (e+Finsupp.single i 1+Finsupp.single (dual i) 1)=orbitWeight e:=by
  funext a
  exact paired_plane_weight a i e

theorem paired_derivative_project (q:Fin 4→ℤ) (i:Axis) (f:P):
    pderiv (dual i) (pderiv i (projectCartan q f))=
      projectCartan q (pderiv (dual i) (pderiv i f)):=by
  ext e
  rw [project_coeff,coeff_pderiv,coeff_pderiv,project_coeff,
    show e+Finsupp.single (dual i) 1+Finsupp.single i 1=
      e+Finsupp.single i 1+Finsupp.single (dual i) 1 by abel,paired_orbit_weight]
  split
  · simp only [coeff_pderiv]
    rw [show e+Finsupp.single (dual i) 1+Finsupp.single i 1=
      e+Finsupp.single i 1+Finsupp.single (dual i) 1 by abel]
  · simp only [zero_mul]

theorem trace_project (q:Fin 4→ℤ) (f:P):traceNull (projectCartan q f)=projectCartan q (traceNull f):=by
  simp only [traceNull_apply,map_sum,paired_derivative_project]

theorem trace_weight {q:Fin 4→ℤ} {f:P} (H:ScalarWeightSupport q f):
    ScalarWeightSupport q (traceNull f):=by
  have E:=trace_project q f
  rw [project_same H] at E
  rw [E]
  exact project_weight _ _

end D4FluxActualNullScalarCartanProjection
#print axioms AdS4CFT3.D4FluxActualNullScalarCartanProjection.trace_project
