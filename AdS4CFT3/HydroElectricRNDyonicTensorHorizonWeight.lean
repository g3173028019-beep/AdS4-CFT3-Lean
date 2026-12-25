import AdS4CFT3.HydroElectricRNDyonicTensorRadialEnergy
/-!
# A nonsingular energy for uniqueness of the normalized ingoing shear

For p=r²U, the dyonic RN polynomial is p=(r−h)q, where q is strictly
positive already at the future horizon of a hot brane. Set W=q H′.
The usual norm of the first order equation contains a bad 1/(r−h).
The weighted energy |H|²+(r−h)|W|² instead yields a negative |W|²;
completing its square gives a bounded growth coefficient, including on
the entire real-frequency edge where the usual causal energy loses rank.
-/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open CompactDC.SpinTwo Flow

def q (h n b r:ℝ):ℝ:=r^3+h*r^2+h^2*r-(n^2+b^2)/(4*h)
def qP (h r:ℝ):ℝ:=3*r^2+2*h*r+h^2
def weightSlope (h n b:ℝ) (H:ℝ→ℂ) (r:ℝ):ℂ:=(q h n b r:ℂ)*deriv H r
def gain (h n b r:ℝ) (z:ℂ):ℂ:=(q h n b r:ℂ)⁻¹+2*(r:ℂ)*z
def tipEnergy (h n b:ℝ) (H:ℝ→ℂ) (r:ℝ):ℝ:=
  normSq (H r)+(r-h)*normSq (weightSlope h n b H r)

theorem factorization {h r:ℝ} (hp:h≠0) (rp:r≠0) (n b:ℝ):
    r^2*black h n b r=(r-h)*q h n b r ∧
    2*r*black h n b r+r^2*U1 h n b r=q h n b r+(r-h)*qP h r:=by
  unfold black U1 mass q qP;constructor <;>field_simp [hp,rp] <;>ring

theorem horizon_q {h:ℝ} (hp:h≠0) (n b:ℝ):
    q h n b h=h^2*(4*Real.pi*temperature h n b):=by
  unfold q temperature;field_simp [hp,Real.pi_ne_zero] <;>ring

theorem q_positive {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (hr:h≤r):0<q h n b r:=by
  have q0:0<q h n b h:=by rw [horizon_q hp.ne'];positivity
  have eq:q h n b r-q h n b h=(r-h)*(r^2+2*h*r+3*h^2):=by unfold q;ring
  have rp:=hp.trans_le hr
  have B:0≤(r-h)*(r^2+2*h*r+3*h^2):=mul_nonneg (sub_nonneg.mpr hr) (by positivity)
  linarith

lemma qD (h n b r:ℝ):HasDerivAt (q h n b) (qP h r) r:=by
  have I:=hasDerivAt_id' r
  apply (((((I.fun_pow 3).fun_add ((I.fun_pow 2).const_mul h)).fun_add
    (I.const_mul (h^2)))).sub_const ((n^2+b^2)/(4*h))).congr_deriv
  unfold qP;ring

theorem slope_equation {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ}
    (hp:0<h) (hot:0<temperature h n b) (hr:h<r) (S:shell h n b z H):
    ∃D:ℂ,HasDerivAt (weightSlope h n b H) D r ∧
      ((r-h:ℝ):ℂ)*D=((2*z*(r:ℂ)^2)/(q h n b r:ℂ)-1)*weightSlope h n b H r+2*z*r*H r:=by
  obtain ⟨K,P,E⟩:=S r hr
  have dW:=(qD h n b r).ofReal_comp.fun_mul P.hasDerivAt
  refine ⟨_,dW,?_⟩
  obtain ⟨A,B⟩:=factorization hp.ne' (hp.trans hr).ne' n b
  have Z:((q h n b r:ℂ))≠0:=Complex.ofReal_ne_zero.mpr (q_positive hp hot hr.le).ne'
  unfold ef at E;unfold weightSlope
  have ac:=congrArg (fun x:ℝ=>(x:ℂ)) A;have bc:=congrArg (fun x:ℝ=>(x:ℂ)) B
  push_cast at ac bc E ⊢
  linear_combination (norm:=field_simp [Z] <;>ring) E-
    deriv (deriv H) r*ac-deriv H r*bc

/-- Exact completion for a real radial derivative. Nonpositive Re z makes
the last summand nonpositive. The first square controls growth uniformly
on each bounded exterior interval, right up to the horizon. -/
theorem square_identity {d qv r:ℝ} (nz:qv≠0) (z Y W V:ℂ)
    (eq:(d:ℂ)*V=(2*z*r^2/(qv:ℂ)-1)*W+2*z*r*Y):
    let G:ℂ:=(qv:ℂ)⁻¹+2*r*z
    2*dot Y (W/(qv:ℂ))+normSq W+2*d*dot W V=
      normSq G*normSq Y-normSq (W-G*Y)+(4*r^2*z.re/qv)*normSq W:=by
  have a:=congrArg Complex.re eq;have b:=congrArg Complex.im eq
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.div_ofReal_re,
    Complex.div_ofReal_im] at a b
  dsimp only;unfold dot
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.inv_re,Complex.inv_im,pow_two] at a b ⊢
  linear_combination (norm:=field_simp [nz] <;>ring) 2*W.re*a+2*W.im*b

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
