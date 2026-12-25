import AdS4CFT3.S3Spectrum
import AdS4CFT3.SphereHilbertCasimir
/-! # Skewness of the true quaternion frame derivatives on the polynomial core
Use the already proved skewness of ambient plane rotations and the isometry of
quaternion to real Cartesian 4-space, preserving the actual angular measure.
No integration by parts premise is introduced. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Skew
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes
open AdS4CFT3.AngularCasimir AdS4CFT3.SphereInvariance AdS4CFT3.EuclideanRotations AdS4CFT3.UniformRotation
open MvPolynomial MeasureTheory
open scoped Quaternion InnerProductSpace
local instance : MeasurableSpace H := borel H
local instance : BorelSpace H := ⟨rfl⟩
def coordinates : H ≃ₗᵢ[ℝ] V (Fin 4) where
  toLinearEquiv:=(QuaternionAlgebra.linearEquivTuple _ _ _).trans (WithLp.linearEquiv 2 ℝ (Fin 4→ℝ)).symm
  norm_map' := by
    intro q;apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i:Fin 4,(![q.re,q.imI,q.imJ,q.imK] i)^2=‖q‖^2
    rw [pow_two ‖q‖,←Quaternion.normSq_eq_norm_mul_self]
    simp [Fin.sum_univ_four,Quaternion.normSq_def']
theorem coordinate (q:H) (i:Fin 4) :
    coordinates q i=![q.re,q.imI,q.imJ,q.imK] i := rfl
def coordCL (i:Fin 4) : H→L[ℝ] ℂ :=
  Complex.ofRealCLM.comp <| (PiLp.proj (𝕜:=ℝ) 2 _ i).comp coordinates.toContinuousLinearMap
theorem coordCL_apply (i:Fin 4) (q:H) : coordCL i q=((coordinates q i:ℝ):ℂ) := rfl
def ambient (p:MP) (q:H) : ℂ := eval (fun i=>(coordinates q i:ℂ)) p
def restr (p:MP) : CC := (realPoly p).comp (onSphere coordinates).toContinuousMap
theorem restriction (p:MP) (q:S3) : restr p q=ambient p q.val := by
  let e:=ContinuousMap.evalAlgHom ℂ ℂ ((onSphere coordinates) q)
  change e (aeval xCoord p)=_
  rw [comp_aeval_apply]
  rfl
def J (i:Fin 3) (p:MP) : MP :=
  ![planeRotation 0 1 p-planeRotation 2 3 p,planeRotation 0 2 p+planeRotation 1 3 p,
    planeRotation 0 3 p-planeRotation 1 2 p] i
private theorem J_C (i:Fin 3) (c:ℂ) : J i (C c)=0 := by fin_cases i <;> simp [J,planeRotation]
private theorem J_add (i:Fin 3) (p r:MP) : J i (p+r)=J i p+J i r := by
  fin_cases i <;> simp [J,planeRotation] <;> ring
private theorem J_mul (i:Fin 3) (p r:MP) : J i (p*r)=J i p*r+p*J i r := by
  fin_cases i <;> simp [J,planeRotation,pderiv_mul] <;> ring
theorem ambient_diff (p:MP) (q:H) : DifferentiableAt ℝ (ambient p) q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (differentiableAt_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [ambient])
  | add p r hp hr =>
    have he : ambient (p+r)=fun x=>ambient p x+ambient r x:=by ext x;simp [ambient]
    rw [he];exact hp.fun_add hr
  | mul_X p j hp =>
    have he : ambient (p*X j)=fun x=>ambient p x*coordCL j x:=by funext x;simp [ambient,coordCL_apply]
    rw [he];exact hp.fun_mul (coordCL j).differentiableAt
private theorem coord_velocity (i:Fin 3) (q:H) (j:Fin 4) :
    coordCL j (frame i q)=ambient (J i (X j)) q := by
  fin_cases i <;> fin_cases j <;> simp [coordCL,coordinate,ambient,J,planeRotation,pderiv_X,
    Pi.single_apply,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> rfl
/-- The true Fréchet derivative of an arbitrary polynomial restriction is
the signed sum of two Cartesian plane rotation derivations. -/
theorem frame_polynomial (i:Fin 3) (p:MP) (q:H) : E i (ambient p) q=ambient (J i p) q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : ambient (C c)=fun _=>c:=by funext x;simp [ambient]
    rw [he,J_C];simp [E,ambient]
  | add p r hp hr =>
    have he : ambient (p+r)=fun x=>ambient p x+ambient r x:=by funext x;simp [ambient]
    rw [he,J_add];simp only [ambient,map_add] at *
    change (fderiv ℝ (fun x=>ambient p x+ambient r x) q) (frame i q)=_
    rw [fderiv_fun_add (ambient_diff p q) (ambient_diff r q)]
    exact congrArg₂ (·+·) hp hr
  | mul_X p j hp =>
    have he : ambient (p*X j)=fun x=>ambient p x*coordCL j x:=by funext x;simp [ambient,coordCL_apply]
    unfold E at hp ⊢;rw [he,J_mul,((ambient_diff p q).hasFDerivAt.fun_mul (coordCL j).hasFDerivAt).fderiv]
    have hv:=coord_velocity i q j
    rw [coordCL_apply,ambient] at hv
    simp only [add_apply,smul_apply,smul_eq_mul,hp,coordCL_apply,ambient,map_add,map_mul,eval_X,hv]
    ring
def pair (p r:MP) := AdS4CFT3.SphereHilbertCasimir.cPair area (restr p) (restr r)
theorem pair_euclidean (p r:MP) : pair p r=AdS4CFT3.SphereHilbertCasimir.pair p r := by
  change AdS4CFT3.SphereHilbertCasimir.cPair area (restr p) (restr r)=
    AdS4CFT3.SphereHilbertCasimir.cPair (AdS4CFT3.SphereHilbertCasimir.angular (Fin 4)) (realPoly p) (realPoly r)
  rw [AdS4CFT3.SphereHilbertCasimir.cPair_integral,AdS4CFT3.SphereHilbertCasimir.cPair_integral]
  exact (angular_preserving coordinates).integral_comp (onSphere coordinates).measurableEmbedding
    (fun x => inner ℂ (realPoly p x) (realPoly r x))
theorem skew (i:Fin 3) (p r:MP) : pair p (J i r)+pair (J i p) r=0 := by
  have h:=fun a b : Fin 4 => AdS4CFT3.SphereHilbertCasimir.skew_rotation a b p r
  simp only [pair_euclidean,J]
  fin_cases i <;> simp [AdS4CFT3.SphereHilbertCasimir.pair,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at h ⊢ <;> 
    first | linear_combination h 0 1-h 2 3 | linear_combination h 0 2+h 1 3 | linear_combination h 0 3-h 1 2
#print axioms frame_polynomial
#print axioms skew
end AdS4CFT3.OneLoop.S3Skew
