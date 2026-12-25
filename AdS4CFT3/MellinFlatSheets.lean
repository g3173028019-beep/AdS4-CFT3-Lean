import AdS4CFT3.MellinFlatReal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Boundary values of the limiting flat-space square root

For the complex variable u = -s we approach the negative axis through the
upper/lower half-plane. The *s*-channel upper-minus-lower discontinuity
uses these in the opposite order. A single-valued polynomial counterterm
cancels. This concerns the limiting amplitude, not finite-radius Mellin poles. -/
namespace AdS4CFT3.MellinFlatSheets
open Real Complex Filter Set
open scoped Topology
noncomputable section
def root (u:ℂ):ℂ:=Complex.exp (Complex.log u/2)
def branch (n:ℕ)(u:ℂ):=u^n*root u
theorem euclidean {u:ℝ}(hu:0<u):root u=(Real.sqrt u:ℂ):=by
  unfold root
  rw [←Complex.ofReal_log hu.le,←Complex.ofReal_ofNat 2,←Complex.ofReal_div,←Complex.ofReal_exp]
  congr 1;rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hu];congr 1;ring
theorem upper {x:ℝ}(hx:0<x):Tendsto root (𝓝[{z:ℂ|0≤z.im}] (-(x:ℂ))) (𝓝 ((Real.sqrt x:ℂ)*I)):=by
  have h:=Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z:=-(x:ℂ)) (by simpa using hx) (by simp)
  have e: Complex.exp ((((Real.log x:ℝ):ℂ)+(Real.pi:ℂ)*I)/2)=(Real.sqrt x:ℂ)*I:=by
    rw [add_div,show (Real.pi:ℂ)*I/2=Real.pi/2*I by ring,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
    have z:=euclidean hx;unfold root at z;rw [←Complex.ofReal_log hx.le] at z;rw [z]
  apply Filter.Tendsto.congr' (f₁:=fun z:ℂ=>Complex.exp (Complex.log z/2)) (Eventually.of_forall (fun _=>rfl))
  simpa [Complex.norm_real,Real.norm_of_nonneg hx.le,e] using (h.div_const (2:ℂ)).cexp
theorem lower {x:ℝ}(hx:0<x):Tendsto root (𝓝[{z:ℂ|z.im<0}] (-(x:ℂ))) (𝓝 (-((Real.sqrt x:ℂ)*I))):=by
  have h:=Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z:=-(x:ℂ)) (by simpa using hx) (by simp)
  have e: Complex.exp ((((Real.log x:ℝ):ℂ)-(Real.pi:ℂ)*I)/2)= -((Real.sqrt x:ℂ)*I):=by
    rw [sub_div,show (Real.pi:ℂ)*I/2=Real.pi/2*I by ring,Complex.exp_sub,Complex.exp_pi_div_two_mul_I]
    have z:=euclidean hx;unfold root at z;rw [←Complex.ofReal_log hx.le] at z;rw [z,div_I]
  apply Filter.Tendsto.congr' (f₁:=fun z:ℂ=>Complex.exp (Complex.log z/2)) (Eventually.of_forall (fun _=>rfl))
  simpa [Complex.norm_real,Real.norm_of_nonneg hx.le,e] using (h.div_const (2:ℂ)).cexp
/-- C is any contact polynomial; in fact continuity, rather than its degree,
is sufficient for its cut to vanish. p is the angular tensor or residue. -/
theorem with_contact {x:ℝ}(hx:0<x)(n:ℕ)(p:ℂ)(Q:ℂ→ℂ)(hq:ContinuousAt Q (-(x:ℂ))):
    let F:=fun z:ℂ=>p*branch n z+Q z
    let a:=p*(-(x:ℂ))^n*(Real.sqrt x:ℂ)*I
    Tendsto F (𝓝[{z:ℂ|0≤z.im}] (-(x:ℂ))) (𝓝 (a+Q (-(x:ℂ)))) ∧
    Tendsto F (𝓝[{z:ℂ|z.im<0}] (-(x:ℂ))) (𝓝 (-a+Q (-(x:ℂ)))) ∧
    (-a+Q (-(x:ℂ)))-(a+Q (-(x:ℂ)))= -2*a:=by
  dsimp only
  constructor
  · have j:=(((continuous_id.pow n).continuousAt.continuousWithinAt.tendsto).mul (upper hx)).const_mul p
    convert! j.add hq.continuousWithinAt.tendsto using 1
    congr 1;simp only [Pi.pow_apply,id_eq];ring
  constructor
  · have j:=(((continuous_id.pow n).continuousAt.continuousWithinAt.tendsto).mul (lower hx)).const_mul p
    convert! j.add hq.continuousWithinAt.tendsto using 1
    congr 1;simp only [Pi.pow_apply,id_eq];ring
  · ring
#print axioms with_contact
end
end AdS4CFT3.MellinFlatSheets
