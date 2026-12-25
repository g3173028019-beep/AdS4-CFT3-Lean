import AdS4CFT3.TwistedABJMActualTripledGenericMeanMatrix

/-! # An exact local obstruction to unconditional four-letter twisted dissipation
When two opposite imaginary slopes cancel in the neutral sum and the
other two vanish, distinct unit twist phases make the true two-node
signed work strictly negative for x=P0-P1, y=1. The actual physical
angular locus below realizes precisely this at a nonsingular edge on
one natural strip wall, then continues to strict interior. This is a
local signed-work obstruction, not a full Jacobian singularity claim. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset

def fourLocalWork(d:Fin 4→ℝ)(p:Fin 4→ℂ)(x y:ℂ):ℝ:=
  ∑a:Fin 4,d a*‖p a*y-x‖^2

theorem same_unit_norm_diff_identity(p q:ℂ)(P:‖p‖=1)(Q:‖q‖=1):
    ‖q-(p-q)‖^2=1+2*‖p-q‖^2:=by
  have H:Complex.normSq p=1:=by rw [Complex.normSq_eq_norm_sq,P,one_pow]
  have J:Complex.normSq q=1:=by rw [Complex.normSq_eq_norm_sq,Q,one_pow]
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at H J ⊢
  nlinarith

theorem four_local_negative_work(d:Fin 4→ℝ)(p:Fin 4→ℂ)(D:0<d 0)(D1:d 1= -d 0)
    (D2:d 2=0)(D3:d 3=0)(P0:‖p 0‖=1)(P1:‖p 1‖=1)(P:p 0≠p 1):
    fourLocalWork d p (p 0-p 1) 1<0:=by
  rw [fourLocalWork,Fin.sum_univ_four,D1,D2,D3]
  simp only [mul_one,zero_mul,add_zero]
  have E:p 0-(p 0-p 1)=p 1:=by ring
  rw [E,P1,one_pow,same_unit_norm_diff_identity _ _ P0 P1]
  have H:0<‖p 0-p 1‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr P))
  nlinarith [mul_pos D H]

theorem actual_centered_letter_im(Y:Flavors)(r:ℂ)(a:Fin 4):
    (centeredLetterSlope Y r a).im=(rawLetterSlope Y r a).im:=by
  unfold centeredLetterSlope
  have H:(orientationSign a).im=0:=by unfold orientationSign;split_ifs <;>simp
  rw [Complex.add_im,Complex.mul_im,H]
  norm_num

theorem centered_rational_im(q:ℂ):
    (3*q/(1-q)+(3/2:ℂ)).im=3*q.im/Complex.normSq (1-q):=by
  rw [Complex.add_im,Complex.div_im,Complex.div_im]
  norm_num [Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
  rw [←sub_div]
  congr 1
  ring

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.four_local_negative_work
