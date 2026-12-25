import AdS4CFT3.HorizonChargedChannels
/-! # Uniformizing the two RN electromagnetic--gravitational channels
At a=3/5 the chaotic point sits at the square-root ramification of the KI
eigenbasis in physical K. The uniformizing spectral parameter is t=c−(3−a).
In particular one may not assume that the two projectors or the two individual
master Green functions are holomorphic in physical momentum at that charge. -/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hor.RN.Cover
def coef(a t:ℂ):=3-a+t
def K(a t:ℂ):= -(3-a)+((3-5*a)*t+t^2)/(4*a)
def δ(a t:ℂ):=K a t+coef a t
def mate(a t:ℂ):=5*a-3-t
def b(a t:ℂ):=K a t^2/(2*coef a t)
theorem spectral{a:ℂ}(ha:a≠0)(t:ℂ)(hc:coef a t≠0):
 Sector a (K a t) (coef a t) (b a t):=by
 constructor
 · unfold coef K;field_simp;ring
 · unfold b;field_simp
lemma gap{a:ℂ}(ha:a≠0)(t:ℂ):δ a t=t*coef a t/(4*a):=by
 unfold δ K coef;field_simp;ring
theorem sheets{a:ℂ}(ha:a≠0)(x y:ℂ):
 K a x=K a y ↔ y=x ∨ y=mate a x:=by
 have h:K a x-K a y=(x-y)*(3-5*a+x+y)/(4*a):=by unfold K;ring
 have z:(4:ℂ)*a≠0:=mul_ne_zero (by norm_num) ha
 rw[←sub_eq_zero,h,div_eq_zero_iff,or_iff_left z,mul_eq_zero]
 constructor
 · rintro (l|r)
   · left;linear_combination -l
   · right;unfold mate;linear_combination r
 · rintro (rfl|rfl) <;> simp [mate] <;> ring
theorem slope{a:ℂ}(ha:a≠0)(t:ℂ):HasDerivAt (K a) ((3-5*a+2*t)/(4*a)) t:=by
 apply ((hasDerivAt_const t (-(3-a))).fun_add ((((hasDerivAt_id' t).const_mul (3-5*a)).fun_add (hasDerivAt_pow 2 t)).div_const (4*a))).congr_deriv
 ring
theorem ramification{a:ℂ}(ha:a≠0):
 (deriv (K a) 0=0 ↔ a=3/5) ∧
 (deriv (δ a) 0=(3-a)/(4*a)) ∧
 (∀t:ℂ,K (3/5) t= -(3-3/5)+5*t^2/12):=by
 have c:HasDerivAt (coef a) (1:ℂ) (0:ℂ):=by
  apply ((hasDerivAt_const (0:ℂ) (3-a)).fun_add (hasDerivAt_id' (0:ℂ))).congr_deriv;ring
 refine ⟨?_,?_,?_⟩
 · rw[(slope ha 0).deriv];simp [ha];constructor
   · intro h;linear_combination (norm:=ring) -h/5
   · rintro rfl;norm_num
 · rw[show deriv (δ a) 0=((3-5*a+2*0)/(4*a)+1) from ((slope ha 0).fun_add c).deriv];field_simp;ring
 · intro t;unfold K;ring
theorem two_central_roots(a:ℂ)(c:ℂ):
 (c^2=3*(1+a)*c+4*a*(-(3-a))) ↔ c=3-a ∨ c=4*a:=by
 rw[←sub_eq_zero,show c^2-(3*(1+a)*c+4*a*(-(3-a)))=(c-(3-a))*(c-4*a) by ring,mul_eq_zero];simp only [sub_eq_zero]
end AdS4CFT3.Planar.Hor.RN.Cover
