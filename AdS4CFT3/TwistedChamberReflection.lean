import AdS4CFT3.TwistedChamberCounting
/-! # Anti-linear Bethe branch involution with its exact integer shift
On the right-half chamber the principal scattering logarithm transforms
with a nonzero −2πi, not by naive conjugation. The identity is continued
using exact complex line secants and checked at the reference point. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset Set
def bar (z:ℂ):ℂ:=starRingEnd ℂ z
def flip (z:ℂ):ℂ:= -bar z
def period:ℂ:=2*(Real.pi:ℂ)*I
theorem flip_strip {a:ℂ}(ha:InStrip a):InStrip (flip a):=by simpa [InStrip,flip,bar] using ha
private theorem zero_strip:InStrip 0:=by unfold InStrip;simpa using Real.pi_pos
private theorem line_flip (a b:ℂ)(t:ℝ):line (flip a) (flip b) t=flip (line a b t):=by
  simp only [line,flip,bar,map_add,map_mul,map_sub,Complex.conj_ofReal];ring
private theorem exp_flip (a:ℂ):Complex.exp (flip a)=(bar (Complex.exp a))⁻¹:=by rw [flip,bar,Complex.exp_neg,Complex.exp_conj];rfl
private theorem scatter_flip (a:ℂ):scatter (Complex.exp (flip a))= -bar (scatter (Complex.exp a)):=by
  rw [exp_flip,scatter_reciprocal (by simp [bar,Complex.exp_ne_zero])];unfold bar;rw [scatter_conj,neg_neg]
theorem avg_flip (a b:ℂ):avg (flip a) (flip b)= -bar (avg a b):=by
  unfold avg;simp_rw [line_flip,scatter_flip];rw [intervalIntegral.integral_neg]
  congr 1;exact intervalIntegral.intervalIntegral_conj
theorem L_origin:L 0= -(Real.pi:ℂ)*I:=by
  have argPlus:(1+I:ℂ).arg=Real.pi/4:=by
    have h:=Complex.arg_mul_cos_add_sin_mul_I (r:=Real.sqrt 2) (by positivity) (θ:=Real.pi/4) (by constructor <;>linarith [Real.pi_pos])
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four] at h
    have E:(Real.sqrt 2:ℂ)*(((Real.sqrt 2/2:ℝ):ℂ)+((Real.sqrt 2/2:ℝ):ℂ)*I)=1+I:=by
      have R:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
      push_cast;linear_combination ((1+I)/2)*R
    rw [E] at h;exact h
  have cnj:starRingEnd ℂ (1+I)=1-I:=by simp [sub_eq_add_neg]
  have mn:‖1-I‖=‖1+I‖:=by rw [←cnj,Complex.norm_conj]
  have am:(1-I:ℂ).arg= -(Real.pi/4):=by rw [←cnj,Complex.arg_conj,argPlus,if_neg (by linarith [Real.pi_pos])]
  unfold L;rw [Complex.exp_zero,mul_one];apply Complex.ext
  · simp [Complex.mul_re,Complex.log_re,mn]
  · simp [Complex.mul_im,Complex.log_im,am,argPlus];ring
theorem L_flip {a:ℂ}(ha:InStrip a):L (flip a)=bar (L a)-period:=by
  have z:flip 0=0:=by simp [flip,bar]
  have e:=(averaged_dissipative zero_strip ha).1
  have h:=(averaged_dissipative (flip_strip zero_strip) (flip_strip ha)).1
  rw [avg_flip,z,L_origin,sub_zero] at h;rw [L_origin,sub_zero] at e
  have g:=congrArg (starRingEnd ℂ) e
  simp only [map_sub,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I] at g
  simp only [flip,bar,period] at h ⊢
  linear_combination h-g
#print axioms L_flip
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
