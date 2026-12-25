import AdS4CFT3.D4FluxActualNullFormBasisCharge
import AdS4CFT3.D4FluxActualCartanVectorPlaneCovector
import AdS4CFT3.D4FluxActualScalarPlaneCoefficient

/-! # Pure genuine real exterior-form individual plane pullback

This is the geometric part of the earlier full Cartan
form pullback, separated from the pending differential
generator basis proof. The original exterior algebra action
is the literal exterior map of the actual real coframe
plane turn, and the base rotates by its genuine polynomial
pullback. The true ordered null exterior word gives the
sum of its individual covector weights. Thus the original
geometric action diagonalizes the actual independent null
tensor basis before identifying it with the generator kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanPurePullback
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualScalarPlaneCoefficient (plane_monomial_rotation)
open D4FluxActualScalarPlaneRotation (planePoly planePoint planePoly_eval)
open D4FluxActualNullFormBasisCharge (covector null_exterior_word)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFormCircleCharacter (phase phase_add_charge phase_zero_charge)
open D4FluxActualAmbientExteriorForms (P A Form)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (nullTensorBasis nullTensor_apply nullExbasis polynomialTransform nullCov)
open D4FluxActualAmbientFormEvaluation (evaluate)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxAmbientFormOscillator (Axis End)
open MvPolynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def wordWeight (a:Fin 4) (l:List Axis):ℤ:=(l.map (slotPlaneWeight a)).sum

def exteriorWeight (a:Fin 4) (s:S):ℤ:=∑i∈s,slotPlaneWeight a i

def formWeight (a:Fin 4) (e:Axis→₀ℕ) (s:S):ℤ:=planeMonWeight a e+exteriorWeight a s

theorem sorted_weight (a:Fin 4) (s:S):wordWeight a (s.sort (·≤·))=exteriorWeight a s:=by
  induction s using Finset.induction_on_min with
  | empty=>simp [wordWeight,exteriorWeight]
  | insert i s h IH=>
    have H:i∉s:=fun hi=>lt_irrefl i (h _ hi)
    rw [wordWeight,Finset.sort_insert _ (fun j hj=>(h j hj).le) H,List.map_cons,List.sum_cons,
      exteriorWeight,Finset.sum_insert H]
    change slotPlaneWeight a i+wordWeight a (s.sort (·≤·))=slotPlaneWeight a i+_
    rw [IH]

def planeExteriorTurn (a:Fin 4) (t:ℝ):A→ₐ[ℂ]A:=ExteriorAlgebra.map (planeCovTurn a t)

theorem plane_exterior_null (a:Fin 4) (t:ℝ) (i:Axis):
    planeExteriorTurn a t (covector i)=phase (slotPlaneWeight a i) t • covector i:=by
  change ExteriorAlgebra.map (planeCovTurn a t) (ExteriorAlgebra.ι ℂ (nullCov i))=_
  rw [ExteriorAlgebra.map_apply_ι,planeCov_null,map_smul]
  rfl

theorem plane_exterior_word (a:Fin 4) (t:ℝ) (l:List Axis):
    planeExteriorTurn a t ((l.map covector).prod)=phase (wordWeight a l) t • (l.map covector).prod:=by
  induction l with
  | nil=>simp [wordWeight,phase_zero_charge]
  | cons i l IH=>
    rw [List.map_cons,List.prod_cons,map_mul,plane_exterior_null,IH,smul_mul_assoc,mul_smul_comm,smul_smul]
    change (phase (slotPlaneWeight a i) t*phase (wordWeight a l) t) • _=phase (slotPlaneWeight a i+wordWeight a l) t • _
    rw [phase_add_charge]

theorem plane_exterior_basis (a:Fin 4) (t:ℝ) (s:S):
    planeExteriorTurn a t (nullExbasis s)=phase (exteriorWeight a s) t • nullExbasis s:=by
  rw [null_exterior_word,←sorted_weight]
  exact plane_exterior_word a t _

def planeFormPullback (a:Fin 4) (t:ℝ):End Form:=
  TensorProduct.map (planePoly a t).toLinearMap (planeExteriorTurn a t).toLinearMap

theorem actual_form_plane_basis (a:Fin 4) (t:ℝ) (e:Axis→₀ℕ) (s:S):
    planeFormPullback a t (nullTensorBasis (e,s))=phase (formWeight a e s) t • nullTensorBasis (e,s):=by
  rw [nullTensor_apply,planeFormPullback,TensorProduct.map_tmul]
  change planePoly a t (polynomialTransform (monomial e 1))⊗ₜ[ℂ]planeExteriorTurn a t (nullExbasis s)=_
  rw [plane_monomial_rotation,plane_exterior_basis]
  simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,formWeight,phase_add_charge,mul_comm]

theorem actual_plane_form_evaluation (a:Fin 4) (t:ℝ) (x:Sphere) (T:Form):
    evaluate (complexify x.1) (planeFormPullback a t T)=
      planeExteriorTurn a t (evaluate (complexify (planePoint a t x).1) T):=by
  unfold planeFormPullback
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul f z=>
    rw [TensorProduct.map_tmul]
    change (eval (complexify x.1) (planePoly a t f)) • planeExteriorTurn a t z=
      planeExteriorTurn a t ((eval (complexify (planePoint a t x).1) f) • z)
    have E:=planePoly_eval a t x f
    rw [eval_apply,eval_apply] at E
    rw [E,map_smul]
  | add T U HT HU=>simp only [map_add,HT,HU]

end D4FluxActualFormCartanPurePullback
#print axioms AdS4CFT3.D4FluxActualFormCartanPurePullback.actual_form_plane_basis
#print axioms AdS4CFT3.D4FluxActualFormCartanPurePullback.actual_plane_form_evaluation
