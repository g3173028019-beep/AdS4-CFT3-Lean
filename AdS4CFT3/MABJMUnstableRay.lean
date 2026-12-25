import AdS4CFT3.MABJMPhasePortrait
/-! The positive IR eigenmode enters the physical RG chamber. This
is the exact tangent rather than a numerical shooting direction.
Local/global existence is not presumed by the tangent statement. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

def lambdaPhysical:ℝ:=w0*lampos
def raySlope:ℝ:=kt/lambdaPhysical

theorem lambda_positive:0<lambdaPhysical:=mul_pos w0_positive lam_signs.1

theorem jac_signs:jt<0 ∧ jx<0 ∧ kt<0:=by
  have k:=chamber_Kpos (t:=warner) ⟨le_rfl,warner_range.2.le⟩
  have a:0<1+warner:=by linarith [warner_range.1]
  have b:0<1-warner:=by linarith [warner_range.2]
  have c:0<1-warner^2:=by nlinarith [mul_pos a b]
  unfold jt jx kt
  refine ⟨mul_neg_of_neg_of_pos (by linarith) (by positivity),
    mul_neg_of_neg_of_pos (by linarith) (by positivity),?_⟩
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) a)

theorem unstable_eigenvector:
    jt+jx*raySlope=lambdaPhysical ∧ kt=lambdaPhysical*raySlope:=by
  have e:lampos^2+lampos-4=0:=by
    unfold lampos
    nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤17)]
  have a:jt= -w0:=by
    have h:jt= -1*w0:=(div_eq_iff w0_positive.ne').mp jt_normalized
    linarith
  have b:jx*kt=4*w0^2:=(div_eq_iff (pow_ne_zero _ w0_positive.ne')).mp cross_normalized
  unfold raySlope
  refine ⟨?_,?_⟩
  · apply (eq_of_sub_eq_zero)
    field_simp [lambda_positive.ne']
    rw [a,lambdaPhysical]
    nlinarith [congrArg (fun x:ℝ=>w0^2*x) e,b]
  · field_simp [lambda_positive.ne']

theorem nullcline_tangent:
    jt+jx*(-2*(1+warner)/(1-warner)^3)=0:=by
  unfold jt jx
  field_simp [show 1-warner≠0 by linarith [warner_range.2]]
  ring

theorem unstable_enters_chamber:
    raySlope< -2*(1+warner)/(1-warner)^3 ∧ raySlope<0:=by
  have a:=unstable_eigenvector.1
  have b:=nullcline_tangent
  have c:=lambda_positive
  constructor
  · by_contra! hc
    have hh:=mul_le_mul_of_nonpos_left hc jac_signs.2.1.le
    linarith
  · exact div_neg_of_neg_of_pos jac_signs.2.2 lambda_positive

#print axioms unstable_eigenvector
#print axioms unstable_enters_chamber
end AdS4CFT3.MABJM
