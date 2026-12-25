import AdS4CFT3.ToricGram
/-! Actual differentials of normalized homogeneous projective lifts in
moment and angle coordinates, and equality of the projective metric
with the determinant checked in ToricGram. -/
noncomputable section
namespace AdS4CFT3.ToricLift
open HopfMetric ToricGram Complex
open scoped ComplexConjugate BigOperators
abbrev E (n:ℕ):=EuclideanSpace ℂ (Fin (n+1))
def W (x p:ℝ):ℂ:=(Real.sqrt x:ℂ)*expz p
def dW (x p a b:ℝ):ℂ:=expz p*((a/(2*Real.sqrt x):ℝ)+(Real.sqrt x*b:ℝ)*I)
theorem ew (p:ℝ):‖expz p‖=1:=Circle.norm_coe _
theorem single_deriv {x:ℝ} (hx:0<x) (p a b:ℝ):
    HasDerivAt (fun y:ℝ=>W (x+y*a) (p+y*b)) (dW x p a b) 0:=by
  have dx:HasDerivAt (fun y:ℝ=>x+y*a) a 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add x
  have dp:HasDerivAt (fun y:ℝ=>p+y*b) b 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add p
  have ds:=((dx.sqrt (by simpa using hx.ne')).ofReal_comp)
  have de:HasDerivAt (fun y:ℝ=>expz (p+y*b)) ((b:ℂ)*(I*expz p)) 0:=by
    have D:HasDerivAt (fun y:ℝ=>expz (p+y*b)) (b • (I*expz (p+0*b))) 0:=(expz_deriv _).scomp 0 dp
    simpa only [Complex.real_smul,zero_mul,add_zero] using D
  convert ds.fun_mul de using 1
  · rfl
  · dsimp only [dW];simp only [zero_mul,add_zero,Complex.ofReal_mul];ring
theorem norm_W {x:ℝ} (hx:0≤x) (p:ℝ):‖W x p‖^2=x:=by
  rw [W,norm_mul,ew,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hx]
theorem contract {x:ℝ} (hx:0<x) (p a b:ℝ):
    conj (W x p)*dW x p a b=(a:ℂ)/2+(x*b:ℝ)*I:=by
  have h:(Real.sqrt x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have hsq:(Real.sqrt x:ℂ)^2=(x:ℂ):=by exact_mod_cast Real.sq_sqrt hx.le
  have C:=HopfProjectiveLine.phase_unit p
  rw [W,dW,map_mul,Complex.conj_ofReal]
  calc _=(Real.sqrt x:ℂ)*((a/(2*Real.sqrt x):ℝ)+(Real.sqrt x*b:ℝ)*I):=by linear_combination (Real.sqrt x:ℂ)*((a/(2*Real.sqrt x):ℝ)+(Real.sqrt x*b:ℝ)*I)*C
       _=_:=by
         push_cast;rw [mul_add,show (Real.sqrt x:ℂ)*((a:ℂ)/(2*Real.sqrt x))=a/2 by field_simp [h]]
         linear_combination ((b:ℂ)*I)*hsq
theorem norm_dW {x:ℝ} (hx:0<x) (p a b:ℝ):
    ‖dW x p a b‖^2=a^2/(4*x)+x*b^2:=by
  have H:=Real.sq_sqrt hx.le
  rw [dW,norm_mul,ew,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  rw [←pow_two,←pow_two]
  rw [div_pow,mul_pow,mul_pow,H];ring

def z {n:ℕ} (t p:Vec n):E n:=WithLp.toLp 2 (Fin.cons (W (head t) 0) (fun i=>W (t i) (p i)))
def dz {n:ℕ} (t p a b:Vec n):E n:=WithLp.toLp 2 (Fin.cons (dW (head t) 0 (-(∑i,a i)) 0) (fun i=>dW (t i) (p i) (a i) (b i)))
theorem sphere {n:ℕ} (t p:Vec n) (ht:∀i,0≤t i) (h0:0≤head t):‖z t p‖=1:=by
  have H:‖z t p‖^2=1:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ];change ‖W (head t) 0‖^2+∑i,‖W (t i) (p i)‖^2=1
    simp_rw [norm_W h0,fun i=>norm_W (ht i) (p i)];unfold head;ring
  nlinarith [norm_nonneg (z t p)]
theorem direction {n:ℕ} (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    HasDerivAt (fun r:ℝ=>z (fun i=>t i+r*a i) (fun i=>p i+r*b i)) (dz t p a b) 0:=by
  let F (r:ℝ):=z (fun i=>t i+r*a i) (fun i=>p i+r*b i)
  have h (r:ℝ):head (fun i=>t i+r*a i)=head t+r*(-∑i,a i):=by simp [head,Finset.sum_add_distrib,←Finset.mul_sum];ring
  have H:HasDerivAt (fun r:ℝ=>(F r).ofLp) (dz t p a b).ofLp 0:=by
    apply hasDerivAt_pi.mpr;intro i;refine Fin.cases ?_ (fun j=>?_) i
    · change HasDerivAt (fun r=>W (head (fun l=>t l+r*a l)) 0) (dW (head t) 0 (-∑i,a i) 0) 0
      simp_rw [h];simpa only [mul_zero,add_zero] using single_deriv h0 0 (-∑i,a i) 0
    · exact single_deriv (ht j) (p j) (a j) (b j)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 H
theorem inner_value {n:ℕ} (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    inner ℂ (z t p) (dz t p a b)=((∑i,t i*b i:ℝ):ℂ)*I:=by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  change dW (head t) 0 (-∑i,a i) 0*conj (W (head t) 0)+(∑i,dW (t i) (p i) (a i) (b i)*conj (W (t i) (p i)))=_
  simp_rw [mul_comm (dW _ _ _ _) _,contract h0,fun i=>contract (ht i) (p i) (a i) (b i)]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_neg,Complex.ofReal_sum,Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_mul];ring
theorem tangent_square {n:ℕ} (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    ‖dz t p a b‖^2=(∑i,a i)^2/(4*head t)+(∑i,(a i)^2/(4*t i))+(∑i,t i*(b i)^2):=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  change ‖dW (head t) 0 (-∑i,a i) 0‖^2+∑i,‖dW (t i) (p i) (a i) (b i)‖^2=_
  simp_rw [norm_dW h0,fun i=>norm_dW (ht i) (p i) (a i) (b i)];simp [Finset.sum_add_distrib];ring
theorem metric {n:ℕ} (t p a b:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    ‖dz t p a b‖^2-‖inner ℂ (z t p) (dz t p a b)‖^2=
      dotProduct a ((Rad t).mulVec a)/4+dotProduct b ((Ang t).mulVec b):=by
  rw [inner_value t p a b ht h0,tangent_square t p a b ht h0,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,radial_form,angular_form]
  have e:(∑i,a i^2/(4*t i))=(∑i,a i^2/t i)/4:=by rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
  rw [e];ring
theorem ambient_three (t p a b:Vec 3) (ht:∀i,0<t i) (h0:0<head t):
    fs (z t p) (dz t p a b)=dotProduct a ((Rad t).mulVec a)/4+dotProduct b ((Ang t).mulVec b):=by
  rw [fs,sphere t p (fun i=>(ht i).le) h0.le];simpa using metric t p a b ht h0
end AdS4CFT3.ToricLift
#print axioms AdS4CFT3.ToricLift.direction
#print axioms AdS4CFT3.ToricLift.metric
#print axioms AdS4CFT3.ToricLift.ambient_three
