import AdS4CFT3.D4FluxActualFormCircleCharacter
import AdS4CFT3.D4FluxRealSphereRotationalGreen
import AdS4CFT3.D4FluxActualAmbientFormEvaluation

/-! # Actual geometric pullback of ambient exterior forms under round Hopf rotations

The null-basis phases are now identified with pullback by the
actual composition of four real great-circle rotations, on
both the Cartesian coefficient functions and the covector
slots. Thus the integer charge includes the form index
contribution, and the deck eigenspace is genuinely the
space of descended tensor fields (or the specified twisted
character), rather than a scalar monomial selection rule.
The scalar angular measure is preserved by all four planes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 400000
namespace AdS4CFT3.D4FluxActualFormHopfPullback
open D4FluxAmbientFormOscillator (Axis End)
open D4FluxActualAmbientExteriorForms (P A Form zeroQ)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualAmbientFormEvaluation (evaluate)
open D4FluxRealSphereRotationalGreen (rotate rotate_preserving moved moved_value)
open D4FluxRealSphereAngularMeasure (angular)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane positive weight axis_cases weight_even weight_odd
  Coframe realCov nullify unnullify inverse_null null_even null_odd unnull_even unnull_odd nullCov nullX
  nullCobasis nullCobasis_apply nullTensorBasis nullTensor_apply polynomialTransform
  polynomialInverse poly_left poly_right poly_X poly_C)
open D4FluxActualNullFormBasisCharge (covector null_exterior_word exteriorWeight polynomialWeight
  tensorWeight wordWeight exterior_weight_word)
open D4FluxActualFormCircleCharacter (phase circle circle_basis phase_add_charge phase_zero_charge)
open MvPolynomial MeasureTheory
open scoped TensorProduct
def hopf (t:ℝ):Sphere≃ₜ Sphere:=
  (rotate 0 1 t).trans ((rotate 2 3 t).trans ((rotate 4 5 t).trans (rotate 6 7 t)))
theorem preserving (t:ℝ):MeasurePreserving (hopf t) angular angular:=
  (rotate_preserving 6 7 t).comp ((rotate_preserving 4 5 t).comp
    ((rotate_preserving 2 3 t).comp (rotate_preserving 0 1 t)))
theorem coord_plane (i j a:Axis) (t:ℝ) (n:Sphere):
    coord a (rotate i j t n)=
      if i=j then coord a n else if a=i then (Real.cos t:ℂ)*coord i n-(Real.sin t:ℂ)*coord j n
      else if a=j then (Real.sin t:ℂ)*coord i n+(Real.cos t:ℂ)*coord j n else coord a n:=by
  rw [←moved_value]
  unfold moved
  split_ifs <;>simp [Complex.real_smul,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply]
theorem even_coordinate (a:Fin 4) (t:ℝ) (n:Sphere):
    coord (evenAxis a) (hopf t n)=(Real.cos t:ℂ)*coord (evenAxis a) n-
      (Real.sin t:ℂ)*coord (oddAxis a) n:=by
  fin_cases a <;>simp [hopf,coord_plane,evenAxis,oddAxis,Fin.ofNat] <;>ring
theorem odd_coordinate (a:Fin 4) (t:ℝ) (n:Sphere):
    coord (oddAxis a) (hopf t n)=(Real.cos t:ℂ)*coord (oddAxis a) n+
      (Real.sin t:ℂ)*coord (evenAxis a) n:=by
  fin_cases a <;>simp [hopf,coord_plane,evenAxis,oddAxis,Fin.ofNat] <;>ring
theorem phase_plus (t:ℝ):phase 1 t=(Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ):=by
  unfold phase
  simp only [Int.cast_one,mul_one]
  rw [mul_comm,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring
theorem phase_minus (t:ℝ):phase (-1) t=(Real.cos t:ℂ)-Complex.I*(Real.sin t:ℂ):=by
  rw [phase]
  push_cast
  rw [show Complex.I*(-1)*(t:ℂ)=((-t:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_mul_I]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.ofReal_cos,Complex.ofReal_sin]
  ring
theorem null_value (i:Axis) (n:Sphere):
    eval (complexify n.1) (nullX i)=nullify (fun j=>coord j n) i:=by
  simp [nullX,nullify,map_add,map_smul,smul_eq_mul]
  rfl
theorem null_phase (i:Axis) (t:ℝ) (n:Sphere):
    eval (complexify (hopf t n).1) (nullX i)=phase (weight i) t*eval (complexify n.1) (nullX i):=by
  rw [null_value,null_value]
  have H:=axis_cases i
  by_cases hi:positive i
  · rw [if_pos hi] at H
    rw [←H,null_even,null_even,weight_even,phase_plus,even_coordinate,odd_coordinate]
    simp only [smul_eq_mul]
    linear_combination -(Real.sin t:ℂ)*coord (oddAxis (plane i)) n*Complex.I_mul_I
  · rw [if_neg hi] at H
    rw [←H,null_odd,null_odd,weight_odd,phase_minus,even_coordinate,odd_coordinate]
    simp only [smul_eq_mul]
    linear_combination -(Real.sin t:ℂ)*coord (oddAxis (plane i)) n*Complex.I_mul_I

def polyRotate (t:ℝ):P→ₐ[ℂ] P:=
  (aeval fun i:Axis=>phase (weight i) t • nullX i).comp polynomialInverse
theorem polyRotate_null (t:ℝ) (i:Axis):polyRotate t (nullX i)=phase (weight i) t • nullX i:=by
  rw [polyRotate,AlgHom.comp_apply,D4FluxActualNullCoframeTransform.poly_inverse_coord,aeval_X]
theorem polyRotate_C (t:ℝ) (r:ℂ):polyRotate t (C r)=C r:=by simp [polyRotate]
theorem polyRotate_eval (t:ℝ) (n:Sphere) (f:P):
    eval (complexify n.1) (polyRotate t f)=eval (complexify (hopf t n).1) f:=by
  rw [←poly_right f]
  generalize polynomialInverse f = g
  induction g using MvPolynomial.induction_on with
  | C r=>rw [poly_C,polyRotate_C,eval_C,eval_C]
  | add f g hf hg=>simp [map_add,hf,hg]
  | mul_X f i hf=>rw [map_mul,poly_X,map_mul,map_mul,hf,map_mul,polyRotate_null,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,null_phase]
theorem phase_nat_mul (q:ℤ) (n:ℕ) (t:ℝ):
    phase ((n:ℤ)*q) t=(phase q t)^n:=by
  induction n with
  | zero=>simp [phase_zero_charge]
  | succ n IH=>rw [Nat.cast_succ,add_mul,one_mul,phase_add_charge,IH,pow_succ]
theorem phase_sum (s:Finset Axis) (q:Axis→ℤ) (t:ℝ):
    phase (∑i∈s,q i) t=∏i∈s,phase (q i) t:=by
  induction s using Finset.induction_on with
  | empty=>simp [phase_zero_charge]
  | insert i s hi IH=>rw [Finset.sum_insert hi,Finset.prod_insert hi,phase_add_charge,IH]
theorem polyRotate_monomial (t:ℝ) (e:Axis→₀ℕ):
    polyRotate t (polynomialTransform (monomial e 1))=
      phase (polynomialWeight e) t • polynomialTransform (monomial e 1):=by
  rw [←prod_X_pow_eq_monomial,map_prod,map_prod]
  simp only [map_pow,poly_X,polyRotate_null,smul_pow]
  rw [Finset.prod_smul,polynomialWeight,phase_sum]
  simp only [phase_nat_mul]

def covRotate (t:ℝ):Coframe →ₗ[ℂ] Coframe:=
  nullCobasis.constr ℂ fun i=>phase (weight i) t • nullCov i
theorem covRotate_null (t:ℝ) (i:Axis):covRotate t (nullCov i)=phase (weight i) t • nullCov i:=by
  rw [←nullCobasis_apply,covRotate,Module.Basis.constr_basis,nullCobasis_apply]
theorem covRotate_even (t:ℝ) (a:Fin 4):
    covRotate t (realCov (evenAxis a))=(Real.cos t:ℂ) • realCov (evenAxis a)-
      (Real.sin t:ℂ) • realCov (oddAxis a):=by
  have E:realCov (evenAxis a)=(1/2:ℂ) • (nullCov (evenAxis a)+nullCov (oddAxis a)):=by
    rw [←inverse_null realCov (evenAxis a),unnull_even]
    rfl
  conv_lhs=>rw [E,map_smul,map_add,covRotate_null,covRotate_null,weight_even,weight_odd,
    phase_plus,phase_minus]
  simp only [nullCov,null_even,null_odd,smul_add,smul_sub,smul_smul]
  have Q:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;> ring_nf <;> simp only [Q] <;> ring
theorem covRotate_odd (t:ℝ) (a:Fin 4):
    covRotate t (realCov (oddAxis a))=(Real.cos t:ℂ) • realCov (oddAxis a)+
      (Real.sin t:ℂ) • realCov (evenAxis a):=by
  have E:realCov (oddAxis a)=(-Complex.I/2) • (nullCov (evenAxis a)-nullCov (oddAxis a)):=by
    rw [←inverse_null realCov (oddAxis a),unnull_odd]
    rfl
  conv_lhs=>rw [E,map_smul,map_sub,covRotate_null,covRotate_null,weight_even,weight_odd,
    phase_plus,phase_minus]
  simp only [nullCov,null_even,null_odd,smul_add,smul_sub,smul_smul]
  have Q:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;> ring_nf <;> simp only [Q] <;> ring

def exteriorRotate (t:ℝ):A→ₐ[ℂ] A:=ExteriorAlgebra.map (covRotate t)
theorem exteriorRotate_covector (t:ℝ) (i:Axis):
    exteriorRotate t (covector i)=phase (weight i) t • covector i:=by
  change ExteriorAlgebra.map (covRotate t) (ExteriorAlgebra.ι ℂ (nullCov i))=_
  rw [ExteriorAlgebra.map_apply_ι,covRotate_null,map_smul]
  rfl
theorem exteriorRotate_word (t:ℝ) (l:List Axis):
    exteriorRotate t ((l.map covector).prod)=phase (wordWeight l) t • (l.map covector).prod:=by
  induction l with
  | nil=>simp [wordWeight,phase_zero_charge]
  | cons i l IH=>
    rw [List.map_cons,List.prod_cons,map_mul,exteriorRotate_covector,IH,smul_mul_assoc,mul_smul_comm,smul_smul]
    change (phase (weight i) t*phase (wordWeight l) t) • _=phase (weight i+wordWeight l) t • _
    rw [phase_add_charge]
theorem exteriorRotate_basis (t:ℝ) (s:S):
    exteriorRotate t (D4FluxActualNullCoframeTransform.nullExbasis s)=
      phase (exteriorWeight s) t • D4FluxActualNullCoframeTransform.nullExbasis s:=by
  rw [null_exterior_word,←exterior_weight_word]
  exact exteriorRotate_word t _

def pullback (t:ℝ):End Form:=TensorProduct.map (polyRotate t).toLinearMap (exteriorRotate t).toLinearMap
theorem circle_pullback (t:ℝ):circle t=pullback t:=by
  apply nullTensorBasis.ext
  rintro ⟨e,s⟩
  rw [circle_basis,nullTensor_apply,pullback,TensorProduct.map_tmul]
  change _=polyRotate t (polynomialTransform (monomial e 1))⊗ₜ[ℂ]
    exteriorRotate t (D4FluxActualNullCoframeTransform.nullExbasis s)
  rw [polyRotate_monomial,exteriorRotate_basis]
  simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,tensorWeight,phase_add_charge,mul_comm]
theorem evaluate_pullback (t:ℝ) (n:Sphere) (T:Form):
    evaluate (complexify n.1) (circle t T)=
      exteriorRotate t (evaluate (complexify (hopf t n).1) T):=by
  rw [circle_pullback]
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    rw [pullback,TensorProduct.map_tmul]
    simp only [D4FluxActualAmbientFormEvaluation.eval_tmul,AlgHom.toLinearMap_apply]
    rw [polyRotate_eval,map_smul]
  | add T U hT hU=>simp [map_add,hT,hU]
end D4FluxActualFormHopfPullback
#print axioms AdS4CFT3.D4FluxActualFormHopfPullback.circle_pullback
#print axioms AdS4CFT3.D4FluxActualFormHopfPullback.evaluate_pullback
