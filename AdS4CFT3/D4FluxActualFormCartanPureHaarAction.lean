import AdS4CFT3.D4FluxActualFormCartanPurePullback
import AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Pure actual real geometric plane action on exterior-valued Haar L²

The already verified real measure-preserving scalar Haar
pullback and the actual exterior map of the true covector
plane rotation give a bounded operator on the original
grade-p exterior-valued Haar space. Its relation to the
original polynomial exterior pullback is exact on every
actual homogeneous exterior grade, independently of the
pending Cartan generator and rank basis proof.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanPureHaarAction
open D4FluxActualFormCartanPurePullback (planeFormPullback planeExteriorTurn)
open D4FluxActualHaarIndividualPlaneScalarAction (scalarTurn scalarTurn_poly)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxActualHaarFormCircleAction (coordsCLM)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate)
open D4FluxActualAmbientExteriorForms (P A Form actual)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxActualHaarExteriorAdjoint (coeff_tmul_basis)
open D4FluxActualFormRadialHarmonicDecomposition (gradeOnly gradeOnly_mem grade_span)
open D4FluxActualFormHomogeneousShellRank (tensorBasis basis_apply)
open D4FluxAmbientFormOscillator (degree)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def planeMatrixEntry (a:Fin 4) (t:ℝ) (s r:S):ℂ:=exbasis.repr (planeExteriorTurn a t (exbasis r)) s

def planeTurnRow (p:ℕ) (a:Fin 4) (t:ℝ) (s:Grade p):H p→L[ℂ]HilbScalar:=
  ∑r:Grade p,planeMatrixEntry a t s.val r.val • ((scalarTurn a t).comp
    ((ContinuousLinearMap.proj r).comp (coordsCLM p).toContinuousLinearMap))

def planeHaarTurn (p:ℕ) (a:Fin 4) (t:ℝ):H p→L[ℂ]H p:=
  (coordsCLM p).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (planeTurnRow p a t))

theorem planeTurn_coordinate (p:ℕ) (a:Fin 4) (t:ℝ) (s:Grade p) (v:H p):
    coordinates p (planeHaarTurn p a t v) s=
      ∑r:Grade p,planeMatrixEntry a t s.val r.val • scalarTurn a t (coordinates p v r):=by
  change (coordsCLM p) ((coordsCLM p).symm (fun s=>planeTurnRow p a t s v)) s=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [planeTurnRow,coordsCLM,coordinates]

theorem planeTurn_basis (p:ℕ) (a:Fin 4) (t:ℝ) (f:P) (r:S) (hr:r.card=p):
    planeHaarTurn p a t (restrict p (f⊗ₜ[ℂ]exbasis r))=
      restrict p (planeFormPullback a t (f⊗ₜ[ℂ]exbasis r)):=by
  apply (coordinates p).injective
  funext s
  rw [planeTurn_coordinate,restrict_coordinate,planeFormPullback,TensorProduct.map_tmul]
  change _=embed (evalPoly (coeff s.val (planePoly a t f⊗ₜ[ℂ]planeExteriorTurn a t (exbasis r))))
  rw [coeff_tmul,map_smul,map_smul]
  simp only [restrict_coordinate,coeff_tmul_basis]
  let j:Grade p:=⟨r,hr⟩
  rw [Finset.sum_eq_single j]
  · change planeMatrixEntry a t s.val r • scalarTurn a t (embed (evalPoly (if r=r then f else 0)))=_
    rw [if_pos rfl,scalarTurn_poly]
    rfl
  · intro i _ H
    have N:r≠i.val:=fun E=>H (Subtype.ext E.symm)
    rw [if_neg N]
    simp
  · simp

theorem actual_planeTurn_restrict (p:ℕ) (a:Fin 4) (t:ℝ) {T:Form} (D:degree actual T=(p:ℂ) • T):
    planeHaarTurn p a t (restrict p T)=restrict p (planeFormPullback a t T):=by
  have K:T∈Submodule.span ℂ (tensorBasis '' {s|s.2.card=p}):=by
    rw [←grade_span]
    exact (gradeOnly_mem _ _).mpr D
  clear D
  induction K using Submodule.span_induction with
  | mem T H=>rcases H with ⟨s,hs,rfl⟩;rw [basis_apply];exact planeTurn_basis p a t _ _ hs
  | zero=>simp
  | add x y _ _ hx hy=>simp only [map_add,hx,hy]
  | smul r x _ hx=>simp only [map_smul,hx]


end D4FluxActualFormCartanPureHaarAction
#print axioms AdS4CFT3.D4FluxActualFormCartanPureHaarAction.actual_planeTurn_restrict
