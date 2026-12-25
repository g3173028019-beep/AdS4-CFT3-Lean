import AdS4CFT3.ProjectiveHyperplane
/-! Kähler/RR form on the actual toric CP² hyperplane and CP³. The
area units are fixed rather than inferred from symmetry: in every
open simplex chart dα=Σ dt_i∧dφ_i, J=dα/2. -/
noncomputable section
namespace AdS4CFT3.ToricKahler
open ToricGram ToricLift HopfMetric ProjectiveHyperplane Complex
open scoped ComplexConjugate BigOperators
theorem cell {x:ℝ} (hx:0<x) (p a b A B:ℝ):
    (conj (dW x p a b)*dW x p A B).im=(a*B-b*A)/2:=by
  let w (s r:ℝ):ℂ:=(s/(2*Real.sqrt x):ℝ)+(Real.sqrt x*r:ℝ)*I
  have e:conj (dW x p a b)*dW x p A B=conj (w a b)*w A B:=by
    change conj (expz p*w a b)*(expz p*w A B)=_;rw [map_mul]
    linear_combination (conj (w a b)*w A B)*(HopfProjectiveLine.phase_unit p)
  rw [e];simp only [w,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,neg_zero,zero_add,add_zero];field_simp [(Real.sqrt_pos.mpr hx).ne'] <;> ring
def bracket {n:ℕ} (a b A B:Vec n):ℝ:=∑i,(a i*B i-b i*A i)
theorem curvature_tensor {n:ℕ} (t p a b A B:Vec n) (ht:∀i,0<t i) (h0:0<head t):
    (inner ℂ (dz t p a b) (dz t p A B)).im=bracket a b A B/2:=by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,Complex.add_im,Complex.im_sum]
  change (dW (head t) 0 (-∑i,A i) 0*conj (dW (head t) 0 (-∑i,a i) 0)).im+
    (∑i,(dW (t i) (p i) (A i) (B i)*conj (dW (t i) (p i) (a i) (b i))).im)=_
  simp_rw [mul_comm (dW _ _ _ _) _,cell h0,fun i=>cell (ht i) (p i) (a i) (b i) (A i) (B i)]
  simp only [mul_zero,zero_mul,sub_zero,zero_div,zero_add,bracket,Finset.sum_div]
theorem cp2 (t p a b A B:Vec 2) (ht:∀i,0<t i) (h0:0<head t):
    extDeriv HopfCalibration.α (append (z t p)) ![append (dz t p a b),append (dz t p A B)]=bracket a b A B:=by
  rw [HopfCalibration.curvature,inner_preserved,curvature_tensor t p a b A B ht h0];ring
theorem cp3 (t p a b A B:Vec 3) (ht:∀i,0<t i) (h0:0<head t):
    extDeriv HopfCalibration.α (z t p) ![dz t p a b,dz t p A B]=bracket a b A B:=by
  rw [HopfCalibration.curvature,curvature_tensor t p a b A B ht h0];ring
end AdS4CFT3.ToricKahler
#print axioms AdS4CFT3.ToricKahler.cp2
#print axioms AdS4CFT3.ToricKahler.cp3
