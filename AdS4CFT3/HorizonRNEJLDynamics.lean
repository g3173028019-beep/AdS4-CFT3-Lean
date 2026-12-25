import AdS4CFT3.HorizonRNEJLPotential
import AdS4CFT3.HorizonRNRadial
/-! # Same charged solution solves the published Schwarzschild KI equation
At real radius u=1/r the actual ingoing Eddington--Finkelstein mode is
changed to Φ=e^{-sτ}w/(K+cu). Both true radial derivative identities,
the full EJL potential, and the physical Robin trace are proved. -/
noncomputable section
set_option maxHeartbeats 750000
open Real Complex Set
namespace AdS4CFT3.Planar.Hor.RN.Sch
open EJLPotential
def E(a:ℝ)(s:ℂ)(u:ℝ):=Complex.exp (-s*(DC.depth a u:ℂ))
def G(K c:ℂ)(Y:ℝ→ℂ)(u:ℝ):=Y u/d K c u
def Dg(K c:ℂ)(Y P:ℝ→ℂ)(u:ℝ):=P u/d K c u-c*Y u/(d K c u)^2
def potmom(a:ℝ)(K c:ℂ)(Y P:ℝ→ℂ)(u:ℝ):=RN.f a u*Dg K c Y P u
def phi(a:ℝ)(K c s:ℂ)(Y:ℝ→ℂ)(u:ℝ):=E a s u*G K c Y u
def pi(a:ℝ)(K c s:ℂ)(Y P:ℝ→ℂ)(u:ℝ):=E a s u*(potmom a K c Y P u-s*G K c Y u)
lemma ED{a u:ℝ}(ha:a<3)(s:ℂ)(hu:u∈Ico (0:ℝ) 1):HasDerivAt (E a s) (-s/RN.f a u*E a s u) u:=by
 apply (((DC.depthD ha hu.1 hu.2).ofReal_comp.const_mul (-s)).cexp).congr_deriv
 rw[Radial.fE];unfold E;push_cast;ring
lemma GD{a:ℝ}{K c b s:ℂ}{Y P Z:ℝ→ℂ}(w:Radial.Wave a K c b s Y P Z){u:ℝ}(h:u∈Ico (0:ℝ) 1)(d0:d K c u≠0):
 HasDerivAt (G K c Y) (Dg K c Y P u) u:=by
 apply ((w.yd u h).fun_div (dd K c (u:ℂ)).comp_ofReal d0).congr_deriv;unfold Dg;field_simp[d0] <;> ring
lemma QD{a:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z:ℝ→ℂ}(w:Radial.Wave a K c b s Y P Z){u:ℝ}(h:u∈Ico (0:ℝ) 1)(d0:d K c u≠0):
 HasDerivAt (potmom a K c Y P) (2*s*Dg K c Y P u+plusV a K c b u*G K c Y u) u:=by
 have nf:RN.f a u≠0:=by rw[Radial.fE];exact Complex.ofReal_ne_zero.mpr (positive ha h.1 h.2).ne'
 have dz:Z u= -(((RN.fp a u-2*s)*d K c u-2*c*RN.f a u)*P u+2*c*(s-b)*Y u)/(RN.f a u*d K c u):=by
    apply (eq_div_iff (mul_ne_zero nf d0)).mpr;have e:=w.eq u h;unfold equation at e;linear_combination (norm:=ring) e
 have d:=(dd K c (u:ℂ)).comp_ofReal
 apply ((fd (a:ℂ) (u:ℂ)).comp_ofReal.fun_mul (((w.pd u h).fun_div d d0).fun_sub (((w.yd u h).const_mul c).fun_div (d.fun_pow 2) (pow_ne_zero 2 d0)))).congr_deriv
 rw[dz];unfold Dg plusV G;field_simp[d0,nf];ring
theorem physical_schrodinger{a u:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z:ℝ→ℂ}(w:Radial.Wave a K c b s Y P Z)
 (sect:Sector a K c b)(h:u∈Ioo (0:ℝ) 1)(hh:EJLPotential.H (1+(a:ℂ)) a K u≠0)(hc:c-4*(a:ℂ)*(u:ℂ)≠0)
 (he:2*c-3*(1+(a:ℂ))≠0)(hd:d K c u≠0):
 HasDerivAt (phi a K c s Y) (pi a K c s Y P u/RN.f a u) u ∧
 HasDerivAt (pi a K c s Y P) ((s^2/RN.f a u+e36 (1+(a:ℂ)) a K c u)*phi a K c s Y u) u:=by
 have h':u∈Ico (0:ℝ) 1:=⟨h.1.le,h.2⟩
 have nf:RN.f a u≠0:=by rw[Radial.fE];exact Complex.ofReal_ne_zero.mpr (positive ha h.1.le h.2).ne'
 constructor
 · apply ((ED ha s h').fun_mul (GD w h' hd)).congr_deriv
   unfold pi potmom;field_simp[nf];ring
 · rw[matching sect (Complex.ofReal_ne_zero.mpr h.1.ne') hh hc he hd]
   apply ((ED ha s h').fun_mul ((QD ha w h' hd).fun_sub ((GD w h' hd).const_mul s))).congr_deriv
   unfold potmom phi;field_simp[nf];ring
theorem uv_robin{a:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z:ℝ→ℂ}(w:Radial.Wave a K c b s Y P Z)(hk:K≠0):
 phi a K c s Y 0=Y 0/K ∧ (c/K)*phi a K c s Y 0+deriv (phi a K c s Y) 0=UV.source s (Y 0) (P 0)/K:=by
 have h:(0:ℝ)∈Ico 0 1:=by norm_num
 have dd:d K c (0:ℝ)≠0:=by simpa [d] using hk
 have der:=((ED ha s h).fun_mul (GD w h dd)).deriv
 constructor
 · simp[phi,E,DC.depth,G,d]
 · change _+deriv (fun u=>E a s u*G K c Y u) 0=_
   rw[der];simp [phi,E,G,Dg,DC.depth,d,RN.f,UV.source];field_simp[hk];ring
end AdS4CFT3.Planar.Hor.RN.Sch
