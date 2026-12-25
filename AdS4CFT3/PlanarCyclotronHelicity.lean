import AdS4CFT3.PlanarDyonicKubo
/-! # Circular eigenchannels of the full retarded conductivity
λ=tan θ parametrizes exactly unit-normalized electric/magnetic rotations.
The order-λ cyclotron scale and its order-λ² width must not be mixed with the
previous fixed-field ω→0 calculation. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex
def co(l:ℝ):=1/Real.sqrt (1+l^2)
def si(l:ℝ):=l*co l
lemma cp(l:ℝ):0<co l:=div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
lemma unit(l:ℝ):(co l)^2+(si l)^2=1:=by
  unfold si co;have q:0<1+l^2:=by positivity
  field_simp [(Real.sqrt_pos.mpr q).ne'];nlinarith [Real.sq_sqrt q.le]
def hm(l S:ℂ):=(S+I*l)/(1+I*l*S)
def hp(l S:ℂ):=(S-I*l)/(1-I*l*S)
lemma de_pair(c s S:ℂ):de c s S=(c+I*s*S)*(c-I*s*S):=by
  unfold de;linear_combination (norm:=ring) (s^2*S^2)*I_sq
lemma products {c s:ℂ}(cs:c^2+s^2=1)(S:ℂ):
    (c*S+I*s)*(c-I*s*S)=S-I*c*s*(S^2-1) ∧ (c*S-I*s)*(c+I*s*S)=S+I*c*s*(S^2-1):=by
  constructor <;> linear_combination (norm:=ring) S*cs+(-s^2*S)*I_sq
theorem channels {c s l S:ℂ}(cs:c^2+s^2=1)(cn:c≠0)(sl:s=l*c)(nm:1+I*l*S≠0)(np:1-I*l*S≠0):
    de c s S≠0 ∧ xx c s S-I*xy c s S=hm l S ∧ xx c s S+I*xy c s S=hp l S:=by
  have m:c+I*s*S=c*(1+I*l*S):=by rw [sl];ring
  have p:c-I*s*S=c*(1-I*l*S):=by rw [sl];ring
  have d:de c s S≠0:=by rw [de_pair,m,p];exact mul_ne_zero (mul_ne_zero cn nm) (mul_ne_zero cn np)
  have noM:c+I*s*S≠0:=m▸mul_ne_zero cn nm
  have noP:c-I*s*S≠0:=p▸mul_ne_zero cn np
  obtain ⟨km,kp⟩:=products cs S
  refine ⟨d,?_,?_⟩
  · calc xx c s S-I*xy c s S=(S-I*c*s*(S^2-1))/de c s S:=by unfold xx xy;ring
         _=(c*S+I*s)/(c+I*s*S):=by apply (div_eq_div_iff d noM).2;rw [←km,de_pair];ring
         _=hm l S:=by unfold hm;apply (div_eq_div_iff noM nm).2;rw [sl];ring
  · calc xx c s S+I*xy c s S=(S+I*c*s*(S^2-1))/de c s S:=by unfold xx xy;ring
         _=(c*S-I*s)/(c-I*s*S):=by apply (div_eq_div_iff d noP).2;rw [←kp,de_pair];ring
         _=hp l S:=by unfold hp;apply (div_eq_div_iff noP np).2;rw [sl];ring
def dlt(b t l:ℂ):=b+l*t
def freq(b t l:ℝ):=l*(b+l*t)
def Q(b t l A:ℂ):=I*b+(l*dlt b t l)*A
def Dm(b t l A:ℂ):=t+I*dlt b t l*A
def Dp(b t l A:ℂ):=2*b+l*(t-I*dlt b t l*A)
lemma normal_forms(b t l A:ℂ):
    l*dlt b t l+I*l*Q b t l A=l^2*Dm b t l A ∧
    l*dlt b t l-I*l*Q b t l A=l*Dp b t l A:=by
  unfold dlt Q Dm Dp dlt;constructor
  · linear_combination (norm:=ring) (l*b)*I_sq
  · linear_combination (norm:=ring) (-l*b)*I_sq
lemma rescale{b t l A:ℂ}(ln:l≠0)(dn:dlt b t l≠0)(dm:Dm b t l A≠0)(dp:Dp b t l A≠0):
    let w:=l*dlt b t l
    let S:=I*b/w+A
    (1+I*l*S≠0 ∧ 1-I*l*S≠0) ∧
    l^2*hm l S=(Q b t l A+I*l*w)/Dm b t l A ∧
    l^2*hp l S=l*(Q b t l A-I*l*w)/Dp b t l A:=by
  let w:=l*dlt b t l;let q:=Q b t l A
  have wn:w≠0:=mul_ne_zero ln dn
  have eq:I*b/w+A=q/w:=by dsimp [q,Q,w];field_simp [ln,dn] <;> ring
  obtain ⟨nm,np⟩:=normal_forms b t l A
  have em:1+I*l*(q/w)=l^2*Dm b t l A/w:=by rw [←nm];field_simp [wn];ring
  have ep:1-I*l*(q/w)=l*Dp b t l A/w:=by rw [←np];field_simp [wn];ring
  change (1+I*l*(I*b/w+A)≠0 ∧ 1-I*l*(I*b/w+A)≠0) ∧ _ ∧ _
  rw [eq];refine ⟨⟨em▸div_ne_zero (mul_ne_zero (pow_ne_zero 2 ln) dm) wn,ep▸div_ne_zero (mul_ne_zero ln dp) wn⟩,?_,?_⟩
  · change l^2*hm l (q/w)=(q+I*l*w)/_;unfold hm;rw [em];field_simp [wn,ln,dm] <;> ring
  · change l^2*hp l (q/w)=l*(q-I*l*w)/_;unfold hp;rw [ep];field_simp [wn,ln,dp] <;> ring
end AdS4CFT3.Planar.Dyon.Cyclotron
