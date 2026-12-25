import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Lorentzian massless hyperbolic black hole (locally AdS₄), in L=1 units.
The separated radial operator is obtained from the divergence expression;
the inverse-square exterior coordinate and ingoing EF time are actual functions.
The H² scalar Laplace eigenvalue is the standard independent angular input. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def lapse (r:ℝ):ℝ:=r^2-1
def depth (r:ℝ):ℝ:=1/r^2
def tortoise (r:ℝ):ℝ:=Real.log ((r-1)/(r+1))/2
def phase (ω:ℂ)(t:ℝ):ℂ:=Complex.exp (-I*ω*(t:ℂ))
def posPower (p:ℂ)(x:ℝ):ℂ:=Complex.exp (p*(Real.log x:ℂ))

theorem outside {r:ℝ}(hr:1<r):0<lapse r ∧ depth r∈Ioo 0 1:=by
  have N:r^2>1:=by nlinarith[mul_pos (sub_pos.mpr hr) (show 0<r+1 by linarith)]
  exact ⟨sub_pos.mpr N,one_div_pos.mpr (by linarith), by simpa only[depth,one_div] using inv_lt_one_of_one_lt₀ N⟩

theorem horizon_surface_gravity:lapse 1=0 ∧ deriv lapse 1/2=1:=by
  constructor
  · norm_num[lapse]
  · have H:=((hasDerivAt_pow 2 (1:ℝ)).sub_const 1).deriv;change deriv (fun r:ℝ=>r^2-1) 1/2=1;rw[H];norm_num

theorem tortoise_deriv {r:ℝ}(hr:1<r):HasDerivAt tortoise (1/lapse r) r:=by
  have P:r-1≠0:=by linarith
  have Q:r+1≠0:=by linarith
  have F:HasDerivAt (fun x:ℝ=>(x-1)/(x+1)) ((1*(r+1)-(r-1)*1)/(r+1)^2) r:=((hasDerivAt_id r).sub_const 1).div ((hasDerivAt_id r).add_const 1) Q
  have Z:=(((F.log (div_ne_zero P Q)).div_const 2))
  apply Z.congr_deriv;unfold lapse
  rw[show r^2-1=(r-1)*(r+1) by ring];field_simp[P,Q] <;> ring

theorem posPower_deriv (p:ℂ){x:ℝ}(hx:0<x):HasDerivAt (posPower p) (p*posPower p x/(x:ℂ)) x:=by
  have H:=(((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul p).cexp)
  apply H.congr_deriv;unfold posPower;push_cast;ring
theorem phase_deriv (ω:ℂ)(t:ℝ):HasDerivAt (phase ω) ((-I*ω)*phase ω t) t:=by
  have H:=(((hasDerivAt_id t).ofReal_comp.const_mul (-I*ω)).cexp)
  apply H.congr_deriv;unfold phase;simp only[id_eq];push_cast;ring

/-- The divergent exterior tortoise cancels the ingoing horizon factor in
advanced time v=t+r*. The remaining factor is smooth and nonzero all the way to r=1. -/
theorem ingoing_EF (ω:ℂ)(v:ℝ){r:ℝ}(hr:1<r):
    phase ω (v-tortoise r)*posPower (-I*ω/2) (1-depth r)=phase ω v*posPower (I*ω) (r/(r+1)):=by
  have R:0<r:=by linarith
  have A:0<r-1:=by linarith
  have B:0<r+1:=by linarith
  have D:1-depth r=(r-1)*(r+1)/r^2:=by unfold depth;field_simp[R.ne'];ring
  have L:tortoise r-Real.log (1-depth r)/2=Real.log (r/(r+1)):=by
    rw[tortoise,D,Real.log_div A.ne' B.ne',Real.log_div (mul_ne_zero A.ne' B.ne') (pow_ne_zero 2 R.ne'),Real.log_mul A.ne' B.ne',Real.log_pow,Real.log_div R.ne' B.ne'];push_cast;ring
  unfold phase posPower;rw[←Complex.exp_add,←Complex.exp_add];congr 1
  rw[←L];push_cast;ring

def waveDiv (mu:ℝ)(U:ℝ→ℝ→ℂ)(angular:ℝ→ℝ→ℂ)(t r:ℝ):ℂ:=
  -deriv (deriv (fun v=>U v r)) t/(lapse r:ℂ)
  +deriv (fun q:ℝ=>(q:ℂ)^2*(lapse q:ℂ)*deriv (U t) q) r/(r:ℂ)^2
  +angular t r/(r:ℂ)^2-(mu:ℂ)*U t r
def radialDiv (ω:ℂ)(mu lam:ℝ)(R:ℝ→ℂ)(r:ℝ):ℂ:=
  deriv (fun q:ℝ=>(q:ℂ)^2*(lapse q:ℂ)*deriv R q) r/(r:ℂ)^2+
  (ω^2/(lapse r:ℂ)-(lam:ℂ)/(r:ℂ)^2-(mu:ℂ))*R r

theorem separation (ω:ℂ)(mu lam:ℝ)(R:ℝ→ℂ)(t r:ℝ):
    waveDiv mu (fun v q=>phase ω v*R q) (fun v q=> -(lam:ℂ)*(phase ω v*R q)) t r=phase ω t*radialDiv ω mu lam R r:=by
  have D:deriv (phase ω)=fun v=>(-I*ω)*phase ω v:=funext fun v=>(phase_deriv ω v).deriv
  have TT:deriv (deriv (fun v=>phase ω v*R r)) t=(-I*ω)^2*phase ω t*R r:=by
    simp only[deriv_mul_const_field',D,deriv_const_mul_field,deriv_mul_const_field];ring
  have E:(fun q:ℝ=>(q:ℂ)^2*(lapse q:ℂ)*deriv (fun x=>phase ω t*R x) q)=fun q:ℝ=>phase ω t*((q:ℂ)^2*(lapse q:ℂ)*deriv R q):=by ext q;rw[deriv_const_mul_field];ring
  unfold waveDiv radialDiv;rw[TT,E,deriv_const_mul_field];rw[mul_pow,neg_sq,Complex.I_sq];ring

def compactKG (ω:ℂ)(mu lam:ℝ)(F:ℝ→ℂ)(u:ℝ):ℂ:=
  (u:ℂ)*(1-u)*deriv (deriv F) u-(1+(u:ℂ))/2*deriv F u+
    (ω^2/(4*(1-u))-(lam:ℂ)/4-(mu:ℂ)/(4*u))*F u

theorem depth_deriv {r:ℝ}(hr:0<r):HasDerivAt depth (-2/r^3) r:=by
  have H:=((hasDerivAt_const r (1:ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne'))
  apply H.congr_deriv;norm_num;field_simp[hr.ne'] <;> ring

set_option maxHeartbeats 600000 in
theorem exterior_compact_KG (ω:ℂ)(mu lam:ℝ)(F:ℝ→ℂ)
    (hF:∀u∈Ioo 0 1,DifferentiableAt ℝ F u){r:ℝ}(hr:1<r)
    (h2:DifferentiableAt ℝ (deriv F) (depth r)):
    radialDiv ω mu lam (fun q=>F (depth q)) r=4*(depth r:ℂ)*compactKG ω mu lam F (depth r):=by
  have rr:0<r:=by linarith
  let V:=fun q:ℝ=> ((-2*(q-1/q):ℝ):ℂ)*deriv F (depth q)
  have E:(fun q:ℝ=>(q:ℂ)^2*(lapse q:ℂ)*deriv (fun v=>F (depth v)) q) =ᶠ[𝓝 r] V:=by
    filter_upwards[Ioi_mem_nhds hr] with q hq
    have hi:1<q:=hq
    have pos:0<q:=by linarith
    have T:=((hF _ (outside hq).2).hasDerivAt.scomp q (depth_deriv pos)).deriv
    change (q:ℂ)^2*(lapse q:ℂ)*deriv (F ∘ depth) q=_
    rw[T];unfold V lapse;rw[Complex.real_smul];push_cast;field_simp[(Complex.ofReal_ne_zero.mpr pos.ne')] <;> ring
  have D:HasDerivAt (fun q:ℝ=> -2*(q-1/q)) (-2-2/r^2) r:=by
    apply (((hasDerivAt_id r).sub ((hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) rr.ne')).const_mul (-2:ℝ)).congr_deriv;simp only[id_eq];field_simp[rr.ne'] <;> ring
  have J:=(D.ofReal_comp.mul (h2.hasDerivAt.scomp r (depth_deriv rr))).deriv
  have J':deriv V r=((-2-2/r^2:ℝ):ℂ)*deriv F (depth r)+((-2*(r-1/r):ℝ):ℂ)*((-2/r^3:ℝ):ℂ)*deriv (deriv F) (depth r):=by
    convert J using 1 <;> first | rfl | (rw[Complex.real_smul];dsimp only[Function.comp_apply];ring)
  unfold radialDiv compactKG;rw[E.deriv_eq,J'];dsimp only
  generalize F (depth r)=g;generalize deriv F (depth r)=dg;generalize deriv (deriv F) (depth r)=ddg
  have Z:(r:ℂ)^2-1≠0:=by exact_mod_cast (outside hr).1.ne'
  have Z':(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rr.ne'
  have nz:1-1/(r:ℂ)^2≠0:=by field_simp[Z'];exact div_ne_zero Z (pow_ne_zero 2 Z')
  unfold depth lapse;push_cast;field_simp[Z,Z',nz] <;> ring

#print axioms exterior_compact_KG
#print axioms ingoing_EF
end
end AdS4CFT3.Scalar.Thermal
