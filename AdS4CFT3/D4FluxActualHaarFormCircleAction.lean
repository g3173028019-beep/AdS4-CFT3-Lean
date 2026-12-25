import AdS4CFT3.D4FluxActualFormHopfPullback
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Actual round Haar L² pullback on exterior coefficients

The base pullback is the genuine measure-preserving Hopf
rotation on the round sphere. Its finite coframe matrix acts
simultaneously on all exterior coefficients via the actual
exterior algebra map. This is a bounded linear map on the
genuine exterior-valued Haar Hilbert space. On every actual
grade-p polynomial field it intertwines the already constructed
algebraic circle map exactly. Density then gives the group
law and period on all L² equivalence classes, independently
of any assumed spectral decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarFormCircleAction
open D4FluxAmbientFormOscillator (degree)
open D4FluxActualAmbientExteriorForms (P A Form actual)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate
  build build_grade polynomial_restriction_dense)
open D4FluxActualHaarExteriorAdjoint (coeff_tmul_basis)
open D4FluxActualFormRadialHarmonicDecomposition (gradeOnly gradeOnly_mem grade_span)
open D4FluxActualFormHomogeneousShellRank (tensorBasis basis_apply)
open D4FluxActualFormHopfPullback (hopf preserving exteriorRotate polyRotate polyRotate_eval pullback circle_pullback)
open D4FluxActualFormCircleCharacter (circle circle_zero circle_add circle_period circle_commute)
open D4FluxActualFormHopfGenerator (hopf_degree)
open D4FluxRealSphereAngularMeasure (HilbScalar angular embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open MeasureTheory
open scoped TensorProduct

def scalarTurn (t:ℝ):HilbScalar→L[ℂ] HilbScalar:=
  (Lp.compMeasurePreservingₗᵢ ℂ (hopf t) (preserving t)).toContinuousLinearMap
def pullFunction (t:ℝ) (f:C(Sphere,ℂ)):C(Sphere,ℂ):=f.comp (hopf t).toContinuousMap
theorem scalarTurn_embed (t:ℝ) (f:C(Sphere,ℂ)):
    scalarTurn t (embed f)=embed (pullFunction t f):=by
  apply Lp.ext
  have h₁:=Lp.coeFn_compMeasurePreserving (embed f) (preserving t)
  have h₂:=(preserving t).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular f)
  exact h₁.trans (h₂.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular (pullFunction t f)).symm)
theorem scalarTurn_poly (t:ℝ) (f:P):scalarTurn t (embed (evalPoly f))=embed (evalPoly (polyRotate t f)):=by
  rw [scalarTurn_embed]
  apply congrArg embed
  ext x
  change evalPoly f (hopf t x)=evalPoly (polyRotate t f) x
  rw [eval_apply,eval_apply,polyRotate_eval]
def coordsCLM (p:ℕ):H p≃L[ℂ] (Grade p→HilbScalar):=
  PiLp.continuousLinearEquiv 2 ℂ _
def matrixEntry (t:ℝ) (s r:S):ℂ:=exbasis.repr (exteriorRotate t (exbasis r)) s
def turnRow (p:ℕ) (t:ℝ) (s:Grade p):H p→L[ℂ] HilbScalar:=
  ∑r:Grade p,matrixEntry t s.1 r.1 • ((scalarTurn t).comp
    ((ContinuousLinearMap.proj r).comp (coordsCLM p).toContinuousLinearMap))
def turn (p:ℕ) (t:ℝ):H p→L[ℂ] H p:=
  (coordsCLM p).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (turnRow p t))
theorem turn_coordinate (p:ℕ) (t:ℝ) (s:Grade p) (v:H p):
    coordinates p (turn p t v) s=∑r:Grade p,matrixEntry t s.1 r.1 • scalarTurn t (coordinates p v r):=by
  change (coordsCLM p) ((coordsCLM p).symm (fun s=>turnRow p t s v)) s=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [turnRow,coordsCLM,coordinates]
theorem turn_basis (p:ℕ) (t:ℝ) (f:P) (r:S) (hr:r.card=p):
    turn p t (restrict p (f⊗ₜ[ℂ]exbasis r))=restrict p (circle t (f⊗ₜ[ℂ]exbasis r)):=by
  apply (coordinates p).injective
  funext s
  rw [turn_coordinate,restrict_coordinate,circle_pullback,pullback,TensorProduct.map_tmul]
  change _=embed (evalPoly (coeff s.1 (polyRotate t f⊗ₜ[ℂ]exteriorRotate t (exbasis r))))
  rw [coeff_tmul,map_smul,map_smul]
  simp only [restrict_coordinate,coeff_tmul_basis]
  let j:Grade p:=⟨r,hr⟩
  rw [Finset.sum_eq_single j]
  · change matrixEntry t s.1 r • scalarTurn t (embed (evalPoly (if r=r then f else 0)))=_
    rw [if_pos rfl,scalarTurn_poly]
    rfl
  · intro a _ h
    have N:r≠a.1:=fun E=>h (Subtype.ext E.symm)
    rw [if_neg N]
    simp
  · simp
theorem turn_restrict (p:ℕ) (t:ℝ) {T:Form} (hd:degree actual T=(p:ℂ) • T):
    turn p t (restrict p T)=restrict p (circle t T):=by
  have HT:T∈Submodule.span ℂ (tensorBasis '' {s|s.2.card=p}):=by
    rw [←grade_span]
    exact (gradeOnly_mem _ _).mpr hd
  clear hd
  induction HT using Submodule.span_induction with
  | mem T hT=>
    rcases hT with ⟨s,hs,rfl⟩
    rw [basis_apply]
    exact turn_basis p t _ _ hs
  | zero=>simp
  | add x y _ _ hx hy=>simp only [map_add,hx,hy]
  | smul r x _ hx=>simp only [map_smul,hx]
theorem circle_grade (p:ℕ) (t:ℝ) {T:Form} (hd:degree actual T=(p:ℂ) • T):
    degree actual (circle t T)=(p:ℂ) • circle t T:=by
  rw [←circle_commute t _ hopf_degree,hd,map_smul]
theorem extend_equal (p:ℕ) (F G:H p→L[ℂ] H p)
    (he:∀T:Form,degree actual T=(p:ℂ) • T→F (restrict p T)=G (restrict p T)):F=G:=by
  apply ContinuousLinearMap.ext
  intro v
  have HDense:Dense (Set.range (fun f:Grade p→P=>restrict p (build p f))):=polynomial_restriction_dense p
  have C: IsClosed {v:H p|F v=G v}:=isClosed_eq F.continuous G.continuous
  have K:Set.range (fun f:Grade p→P=>restrict p (build p f))⊆{v:H p|F v=G v}:=by
    rintro _ ⟨f,rfl⟩
    exact he _ (build_grade p f)
  have I:closure (Set.range (fun f:Grade p→P=>restrict p (build p f)))⊆{v:H p|F v=G v}:=
    closure_minimal K C
  exact I (HDense v)
theorem turn_zero (p:ℕ):turn p 0=ContinuousLinearMap.id ℂ (H p):=by
  apply extend_equal
  intro T hd
  rw [turn_restrict _ _ hd,circle_zero,ContinuousLinearMap.id_apply]
theorem turn_add (p:ℕ) (t s:ℝ):(turn p t).comp (turn p s)=turn p (t+s):=by
  apply extend_equal
  intro T hd
  rw [ContinuousLinearMap.comp_apply,turn_restrict _ _ hd,
    turn_restrict _ _ (circle_grade _ _ hd),circle_add,turn_restrict _ _ hd]
theorem turn_period (p:ℕ) (t:ℝ):turn p (t+2*Real.pi)=turn p t:=by
  apply extend_equal
  intro T hd
  rw [turn_restrict _ _ hd,turn_restrict _ _ hd,circle_period]
end D4FluxActualHaarFormCircleAction
#print axioms AdS4CFT3.D4FluxActualHaarFormCircleAction.turn_restrict
#print axioms AdS4CFT3.D4FluxActualHaarFormCircleAction.turn_add
