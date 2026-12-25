import AdS4CFT3.D4FluxActualHopfSphereRotation
import AdS4CFT3.D4FluxRaritaHopfPolynomialCharge

/-! # Polynomial Hopf weights are genuine characters of the real rotation

A unitary phase is exp(i q t) for integer q. The previously counted
null-coordinate monomial weights are now identified with the
actual simultaneous four-plane rotation on the true real
sphere. This proves the geometric charge character before
taking any projection or Hilbert-space completion. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHopfChargeEvaluation
open D4FluxActualHopfSphereRotation (hopf coordinate)
open D4FluxRaritaHopfNullClifford (vectorWeight even odd dual spinWeight)
open D4FluxRaritaHopfBasisTransform (U realEntry imagEntry)
open D4FluxRaritaHopfPolynomialCoordinates (z substitute substitute_X substitute_C)
open D4FluxRaritaHopfPolynomialCharge (Ex monoWeight totalWeight)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
def phase (q:ℤ) (t:ℝ):ℂ:=Complex.exp ((q:ℂ)*(t:ℂ)*Complex.I)
theorem phase_ne (q:ℤ) (t:ℝ):phase q t≠0:=Complex.exp_ne_zero _
theorem phase_zero (t:ℝ):phase 0 t=1:=by simp [phase]
theorem phase_time_zero (q:ℤ):phase q 0=1:=by simp [phase]
theorem phase_add (q r:ℤ) (t:ℝ):phase (q+r) t=phase q t*phase r t:=by
  rw [phase,phase,phase,Int.cast_add,add_mul,add_mul,Complex.exp_add]
theorem phase_time_add (q:ℤ) (t s:ℝ):phase q (t+s)=phase q t*phase q s:=by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
theorem phase_neg (q:ℤ) (t:ℝ):phase (-q) t=(phase q t)⁻¹:=by
  simp only [phase,Int.cast_neg,neg_mul,Complex.exp_neg]
theorem phase_norm (q:ℤ) (t:ℝ):‖phase q t‖=1:=by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
theorem phase_trig (q:ℤ) (t:ℝ):
    phase q t=(Real.cos ((q:ℝ)*t):ℂ)+(Real.sin ((q:ℝ)*t):ℂ)*Complex.I:=by
  unfold phase
  rw [show (q:ℂ)*(t:ℂ)=(((q:ℝ)*t:ℝ):ℂ) by push_cast;rfl]
  rw [Complex.exp_mul_I]
  simp
theorem phase_nat_mul (q:ℤ) (r:ℕ) (t:ℝ):phase ((r:ℤ)*q) t=phase q t^r:=by
  induction r with
  | zero=>simp [phase_zero]
  | succ r IH=>
    rw [Nat.cast_succ,add_mul,one_mul,phase_add,IH,pow_succ]
theorem phase_weight (i:Axis) (t:ℝ):
    phase (vectorWeight i) t=(Real.cos t:ℂ)+(vectorWeight i:ℂ)*(Real.sin t:ℂ)*Complex.I:=by
  unfold vectorWeight
  split_ifs <;>simp [phase_trig,Real.cos_neg,Real.sin_neg]
theorem eval_z (i:Axis) (n:Sphere):
    evalPoly (z i) n=coord (even i) n+(vectorWeight i:ℂ)*Complex.I*coord (odd i) n:=by
  rw [z,map_sum,ContinuousMap.sum_apply]
  simp only [map_mul,ContinuousMap.mul_apply,eval_apply,map_C,eval_X,U,realEntry,imagEntry]
  fin_cases i <;>norm_num [even,odd,vectorWeight,Fin.ofNat,Fin.sum_univ_succ,coord]

theorem eval_z_rotate (i:Axis) (t:ℝ) (n:Sphere):
    evalPoly (z i) (hopf t n)=phase (vectorWeight i) t*evalPoly (z i) n:=by
  rw [eval_z,eval_z,phase_weight,coordinate,coordinate]
  have h1:dual (even i)=odd i:=by fin_cases i <;>decide
  have h2:dual (odd i)=even i:=by fin_cases i <;>decide
  have h3:vectorWeight (even i)=1:=by fin_cases i <;>decide
  have h4:vectorWeight (odd i)= -1:=by fin_cases i <;>decide
  have hs:(vectorWeight i:ℂ)^2=1:=by unfold vectorWeight;split_ifs <;>norm_num
  rw [h1,h2,h3,h4]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring_nf
  rw [hs]
  ring

theorem phase_sum {J:Type*} (s:Finset J) (w:J→ℤ) (t:ℝ):
    phase (∑j∈s,w j) t=∏j∈s,phase (w j) t:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [phase_zero]
  | insert j s hj IH=>rw [Finset.sum_insert hj,Finset.prod_insert hj,phase_add,IH]

theorem monomial_rotate (e:Ex) (r:ℂ) (t:ℝ) (n:Sphere):
    evalPoly (substitute (monomial e r)) (hopf t n)=
      phase (monoWeight e) t*evalPoly (substitute (monomial e r)) n:=by
  rw [show monomial e r=C r*∏i∈e.support,(X i:P)^(e i) from monomial_eq]
  simp only [map_mul,map_prod,map_pow,substitute_C,substitute_X,ContinuousMap.mul_apply,ContinuousMap.prod_apply,
    ContinuousMap.pow_apply,eval_z_rotate,mul_pow,←phase_nat_mul,Finset.prod_mul_distrib]
  have H:(∏i∈e.support,phase ((e i:ℤ)*vectorWeight i) t)=phase (monoWeight e) t:=by
    rw [←phase_sum,monoWeight]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  rw [H]
  have C:(evalPoly (C r)) (hopf t n)=(evalPoly (C r)) n:=by simp [eval_apply]
  rw [C]
  ring
end D4FluxActualHopfChargeEvaluation
#print axioms AdS4CFT3.D4FluxActualHopfChargeEvaluation.eval_z_rotate
#print axioms AdS4CFT3.D4FluxActualHopfChargeEvaluation.monomial_rotate
