import AdS4CFT3.TwistedMicroscopic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # Principal logarithm on both radial sides of the unit circle
For 0<θ<2π the pair of actual principal arguments of
1−e^{t+iθ}, 1−e^{−t+iθ} adds to θ−π. The winding is fixed, not assumed:
the product's phase and the common half-plane of the two factors determine
it. This is the branch term in the finite ABJM Bethe potential. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Complex
open scoped Topology
def phase (θ:ℝ):ℂ:=(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I
def node (θ t:ℝ):ℂ:=1-(Real.exp t:ℂ)*phase θ
def logSlope (θ t:ℝ):ℝ:= -(node θ t).arg
@[simp] theorem phase_re (θ:ℝ):(phase θ).re=Real.cos θ:=by simp [phase,-Complex.ofReal_cos,-Complex.ofReal_sin]
@[simp] theorem phase_im (θ:ℝ):(phase θ).im=Real.sin θ:=by simp [phase,-Complex.ofReal_cos,-Complex.ofReal_sin]
@[simp] theorem node_im (θ t:ℝ):(node θ t).im= -Real.exp t*Real.sin θ:=by simp [node,-Complex.ofReal_exp]
@[simp] theorem node_re (θ t:ℝ):(node θ t).re=1-Real.exp t*Real.cos θ:=by simp [node,-Complex.ofReal_exp]
private theorem sin_negative {θ:ℝ}(h:Real.pi<θ)(hπ:θ<2*Real.pi):Real.sin θ<0:=by
  have hh:=Real.sin_pos_of_pos_of_lt_pi (x:=θ-Real.pi) (by linarith) (by linarith)
  simpa [Real.sin_sub] using hh
private theorem nSlit {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi)(t:ℝ):node θ t∈slitPlane:=by
  rw [mem_slitPlane_iff];rcases lt_trichotomy θ Real.pi with h|rfl|h
  · exact Or.inr (by rw [node_im];exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (Real.sin_pos_of_pos_of_lt_pi h0 h).ne')
  · left;simp [node_re];positivity
  · exact Or.inr (by rw [node_im];exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (sin_negative h hπ).ne)
private theorem nonzero {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi)(t:ℝ):node θ t≠0:= by
  intro h;have H:=nSlit h0 hπ t;simpa [h] using H
private theorem phquad (θ:ℝ):phase θ^2+1=2*(Real.cos θ:ℂ)*phase θ:=by
  apply Complex.ext
  · simp [pow_two,-Complex.ofReal_cos,-Complex.ofReal_sin];nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [pow_two,-Complex.ofReal_cos,-Complex.ofReal_sin];ring
private theorem phase_pi (θ:ℝ):phase (θ-Real.pi)= -phase θ:=by
  unfold phase;simp [Real.cos_sub,Real.sin_sub];ring
private theorem product (θ t:ℝ):
    node θ t*node θ (-t)=(↑(Real.exp t+Real.exp (-t)-2*Real.cos θ):ℂ)*phase (θ-Real.pi):=by
  have hE:(Real.exp t:ℂ)*(Real.exp (-t):ℂ)=1:=by
    exact_mod_cast (show Real.exp t*Real.exp (-t)=1 by rw [←Real.exp_add];simp)
  rw [phase_pi];unfold node;simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (phase θ)^2*hE+phquad θ
private theorem coeff_pos {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi)(t:ℝ):
    0<Real.exp t+Real.exp (-t)-2*Real.cos θ:=by
  have hs:=Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<θ/2) (by linarith : θ/2<Real.pi)
  have hh:=Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at hh
  nlinarith [Real.add_one_le_exp t,Real.add_one_le_exp (-t),Real.sin_sq_add_cos_sq (θ/2),sq_pos_of_pos hs]
private theorem one_period {x y:ℝ}(hz:(x:Real.Angle)=(y:Real.Angle))
    (hl: -(2*Real.pi)<x-y)(hu:x-y<2*Real.pi):x=y:=by
  obtain ⟨k,hk⟩:=Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hz
  rcases lt_trichotomy k 0 with h|rfl|h
  · have h':(k:ℝ)≤ -1:=by exact_mod_cast (show k≤ -1 by omega)
    nlinarith [mul_nonneg Real.pi_pos.le (show 0≤ -1-(k:ℝ) by linarith)]
  · simp at hk;linarith
  · have h':1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h')]
theorem branch_sum {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi)(t:ℝ):
    (node θ t).arg+(node θ (-t)).arg=θ-Real.pi:=by
  have harg:(node θ t*node θ (-t)).arg=θ-Real.pi:=by
    rw [product,Complex.arg_real_mul _ (coeff_pos h0 hπ t)];unfold phase
    rw [Complex.ofReal_cos,Complex.ofReal_sin];exact Complex.arg_cos_add_sin_mul_I (θ:=θ-Real.pi) ⟨by linarith,by linarith⟩
  have hco:(((node θ t).arg+(node θ (-t)).arg:ℝ):Real.Angle)=((θ-Real.pi:ℝ):Real.Angle):=by
    rw [Real.Angle.coe_add,←Complex.arg_mul_coe_angle (nonzero h0 hπ t) (nonzero h0 hπ (-t)),harg]
  rcases lt_trichotomy θ Real.pi with h|rfl|h
  · have hn (s:ℝ):(node θ s).arg<0:=Complex.arg_neg_iff.2 (by rw [node_im];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi h0 h))
    apply one_period hco <;>linarith [hn t,hn (-t),Complex.neg_pi_lt_arg (node θ t),Complex.neg_pi_lt_arg (node θ (-t)),Real.pi_pos]
  · have hz (s:ℝ):node Real.pi s= ↑(1+Real.exp s):=by apply Complex.ext <;>simp only [node_re,node_im,Complex.ofReal_re,Complex.ofReal_im,Real.cos_pi,Real.sin_pi] <;>ring
    rw [hz,hz,Complex.arg_ofReal_of_nonneg (by positivity :0≤1+Real.exp t),Complex.arg_ofReal_of_nonneg (by positivity :0≤1+Real.exp (-t))];ring
  · have hn (s:ℝ):0≤(node θ s).arg:=Complex.arg_nonneg_iff.2 (by rw [node_im];exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos _)) (sin_negative h hπ)).le)
    apply one_period hco <;>linarith [hn t,hn (-t),Complex.arg_le_pi (node θ t),Complex.arg_le_pi (node θ (-t)),Real.pi_pos]
theorem log_slope_reflection {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi)(t:ℝ):
    logSlope θ t+logSlope θ (-t)=Real.pi-θ:=by
  unfold logSlope;change -(node θ t).arg+ -(node θ (-t)).arg=_
  linarith [branch_sum h0 hπ t]
theorem continuous_logSlope {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi):Continuous (logSlope θ):=by
  apply continuous_iff_continuousAt.mpr;intro t
  have hk:Continuous (fun s:ℝ=>(Real.exp s:ℂ)):=Complex.continuous_ofReal.comp Real.continuous_exp
  have hc:Continuous (node θ):=continuous_const.sub (hk.mul continuous_const)
  have hz:ContinuousAt (Complex.arg ∘ node θ) t:=(Complex.continuousAt_arg (nSlit h0 hπ t)).comp hc.continuousAt
  exact hz.neg
#print axioms log_slope_reflection
end AdS4CFT3.Twisted.RadialBethe

