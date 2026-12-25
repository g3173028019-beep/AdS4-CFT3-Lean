import AdS4CFT3.HorizonRNFlux
/-! # Real radial propagation of complex RN masters and the conserved Wronskian
The Darboux map is imposed on actual radial derivatives, without assuming
the wave is already holomorphic in a complex radius. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Radial
structure Wave(a K c b s:ℂ)(Y P Z:ℝ→ℂ):Prop where
 yd:∀u∈Ico (0:ℝ) 1,HasDerivAt Y (P u) u
 pd:∀u∈Ico (0:ℝ) 1,HasDerivAt P (Z u) u
 eq:∀u∈Ico (0:ℝ) 1,RN.equation a K c b s u (Y u) (P u) (Z u)=0
theorem transform{a K c b s:ℂ}{Y P Z:ℝ→ℂ}(sc:Sector a K c b)
 (dy:∀u∈Ico (0:ℝ) 1,HasDerivAt Y (P u) u)(dp:∀u∈Ico (0:ℝ) 1,HasDerivAt P (Z u) u)
 (eq:∀u∈Ico (0:ℝ) 1,odd a K c s u (Y u) (P u) (Z u)=0):
 Wave a K c b s (fun u=>even a K c b s u (Y u) (P u)) (fun u=>one K c b s u (Y u) (P u)) (fun u=>two K c b s u (Z u)):=by
 obtain ⟨root,sp⟩:=sc;constructor
 · intro u h;have base:=eq u h
   apply (((((dd K c (u:ℂ)).comp_ofReal).fun_mul (fd a (u:ℂ)).comp_ofReal).fun_mul (dp u h)).fun_sub
     (((((dd K c (u:ℂ)).comp_ofReal).const_mul (s+b)).fun_add ((fd a (u:ℂ)).comp_ofReal.const_mul c)).fun_mul (dy u h))).congr_deriv
   unfold one odd d f fp v at *;linear_combination (norm:=ring) (K+c*(u:ℂ))*base-Y u*sp-(u:ℂ)^2*Y u*root
 · intro u h
   apply (((((dd K c (u:ℂ)).comp_ofReal).fun_mul (dp u h)).fun_sub ((dy u h).const_mul c)).const_mul (s-b)).congr_deriv;unfold two;ring
 · intro u h;have base:=eq u h
   unfold equation even one two odd d f fp v at *
   linear_combination (norm:=ring) (s-b)*(K+c*(u:ℂ))^2*base-(s-b)*(K+c*(u:ℂ))*Y u*sp-(s-b)*(K+c*(u:ℂ))*(u:ℂ)^2*Y u*root
lemma constant {J:Set ℝ}(c:Convex ℝ J){F:ℝ→ℂ}(h:∀u∈J,HasDerivAt F 0 u){u v:ℝ}(hu:u∈J)(hv:v∈J):F u=F v:=by
 have b:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=F) (f':=fun _:ℝ=>(0:ℂ)) (C:=0)
    (fun x hx=>(h x hx).hasDerivWithinAt) (fun _ _=>by norm_num) c hv hu
 exact sub_eq_zero.mp (by simpa using b)
def det(Y P V Q:ℝ→ℂ)(u:ℝ):=Y u*Q u-P u*V u
def invariant(a:ℝ)(K c s:ℂ)(Y P V Q:ℝ→ℂ)(u:ℝ):=
 RN.f a u*Kernel.ex s (DC.depth a u)*det Y P V Q u/(d K c u)^2
lemma fE(a u:ℝ):RN.f a u=(Planar.f a u:ℂ):=by unfold RN.f Planar.f;push_cast;rfl
lemma fpE(a u:ℝ):RN.fp a u=(Planar.fp a u:ℂ):=by unfold RN.fp Planar.fp;push_cast;rfl
theorem invariantD{a u:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z V Q L:ℝ→ℂ}
 (m:Wave a K c b s Y P Z)(n:Wave a K c b s V Q L)(h:u∈Ico (0:ℝ) 1)(hd:d K c u≠0):
 HasDerivAt (invariant a K c s Y P V Q) 0 u:=by
 have nf:RN.f a u≠0:=by rw[fE];exact Complex.ofReal_ne_zero.mpr (Planar.positive ha h.1 h.2).ne'
 have x:=m.eq u h;have y:=n.eq u h;unfold equation at x y
 have w:Y u*L u-Z u*V u= -((RN.fp a u-2*s)*d K c u-2*c*RN.f a u)*det Y P V Q u/(RN.f a u*d K c u):=by
   apply (eq_div_iff (mul_ne_zero nf hd)).mpr;unfold det
   linear_combination (norm:=ring) Y u*y-V u*x
 have e:HasDerivAt (fun t=>Kernel.ex s (DC.depth a t)) ((-2*s)/(RN.f a u)*Kernel.ex s (DC.depth a u)) u:=by
   apply ((((DC.depthD ha h.1 h.2).ofReal_comp.const_mul (-2*s)).cexp)).congr_deriv
   rw[fE];unfold Kernel.ex;push_cast;ring
 have dw:HasDerivAt (det Y P V Q) (Y u*L u-Z u*V u) u:=by
   apply (((m.yd u h).fun_mul (n.pd u h)).fun_sub ((m.pd u h).fun_mul (n.yd u h))).congr_deriv;ring
 apply (((((fd (a:ℂ) (u:ℂ)).comp_ofReal.fun_mul e).fun_mul dw).fun_div (((dd K c (u:ℂ)).comp_ofReal).fun_pow 2) (pow_ne_zero 2 hd))).congr_deriv
 rw[w];field_simp [hd,nf];ring
end AdS4CFT3.Planar.Hor.RN.Radial
