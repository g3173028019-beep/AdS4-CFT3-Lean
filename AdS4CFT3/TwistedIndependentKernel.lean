import AdS4CFT3.TwistedFlavorGenuine
import AdS4CFT3.TwistedFlavorDissipation
/-! # Independent unequal angular flavors: a Möbius coordinate for the true four-chiral interaction
For (π/2±α,π/2±β) the exact scattering rational function is
(sinh z + i cos β)/(sinh z − i cos α).  Its pole-free physical strip
is *asymmetric*: −π/2+α<−Im z<π/2−β. Although individual translated
undeformed coefficients can lose their sign there, the grouped derivative
has strictly negative imaginary part everywhere in this larger strip. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Set Chamber Chamber.Homotopy
/-- The entire positive four-flavor simplex permits either individual angular
split to exceed π/2; only their sum is strictly below π. -/
structure Region where
  α : ℝ
  β : ℝ
  α0 : 0≤α
  β0 : 0≤β
  total : α+β<Real.pi
structure Split where
  α : ℝ
  β : ℝ
  α0 : 0≤α
  β0 : 0≤β
  αh : α<Real.pi/2
  βh : β<Real.pi/2
def Split.wide (p:Split):Region:=⟨p.α,p.β,p.α0,p.β0,by linarith [p.αh,p.βh]⟩
instance :Coe Split Region:=⟨Split.wide⟩
theorem Region.απ (p:Region):p.α<Real.pi:=by linarith [p.β0,p.total]
theorem Region.βπ (p:Region):p.β<Real.pi:=by linarith [p.α0,p.total]
def lower (p:Region):ℝ:= -(Real.pi/2)+p.α
def upper (p:Region):ℝ:=Real.pi/2-p.β
def allowed (p:Region)(q:ℝ):Prop:=q∈Ioo (lower p) (upper p)
def window (p:Region)(z:ℂ):Prop:=allowed p (-z.im)
def a (p:Region):ℝ:=Real.cos p.α
def b (p:Region):ℝ:=Real.cos p.β
def lift (p:Region):Mass:=raw 0 (Strip.imShift p.α) (Strip.imShift p.β)
def pole (c:ℝ)(z:ℂ):ℂ:=Complex.sinh z+(c:ℂ)*I
def chi (p:Region)(z:ℂ):ℂ:=pole (b p) z/pole (-a p) z
def logChi (p:Region)(z:ℂ):ℂ:=Complex.log (-chi p z)-Homotopy.center
def coeff (p:Region)(z:ℂ):ℂ:=Complex.cosh z/pole (b p) z-Complex.cosh z/pole (-a p) z
theorem bounds (p:Split):lower p<0 ∧ 0<upper p:=by change -(Real.pi/2)+p.α<0 ∧ 0<Real.pi/2-p.β;constructor <;>linarith [p.αh,p.βh]
theorem cospos (p:Split):0<a p ∧ 0<b p:=by
  change 0<Real.cos p.α ∧ 0<Real.cos p.β
  constructor <;>apply Real.cos_pos_of_mem_Ioo <;>constructor <;>linarith [p.α0,p.β0,p.αh,p.βh,Real.pi_pos]
theorem angles {p:Region}{q:ℝ}(h:allowed p q):angle q:=by
  obtain ⟨l,u⟩:=h;unfold lower at l;unfold upper at u;constructor <;>linarith [p.α0,p.β0]
theorem sin_range {p:Region}{q:ℝ}(h:allowed p q): -a p<Real.sin q ∧ Real.sin q<b p:=by
  have r:=angles h;obtain ⟨l,u⟩:=h
  have p1:Real.sin (lower p)= -a p:=by unfold lower a;rw [neg_add_eq_sub,Real.sin_sub_pi_div_two]
  have p2:Real.sin (upper p)=b p:=by unfold upper b;rw [Real.sin_pi_div_two_sub]
  constructor
  · rw [←p1];apply Real.strictMonoOn_sin _ ⟨r.1.le,r.2.le⟩ l;unfold lower;constructor <;>linarith [p.α0,p.απ,Real.pi_pos]
  · rw [←p2];apply Real.strictMonoOn_sin ⟨r.1.le,r.2.le⟩ _ u;unfold upper;constructor <;>linarith [p.β0,p.βπ,Real.pi_pos]
theorem sumpos (p:Region):0<a p+b p:=by
  have lw:lower p<upper p:=by unfold lower upper;linarith [p.total]
  have q:allowed p ((lower p+upper p)/2):=⟨by linarith,by linarith⟩
  have L:=sin_range q;linarith [L.1,L.2]
theorem abs_a_le (p:Region):|a p|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
theorem abs_b_le (p:Region):|b p|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
private theorem four_values (p:Region):lift p 0=Strip.imShift p.α ∧ lift p 1= -Strip.imShift p.α ∧ lift p 2=Strip.imShift p.β ∧ fourth (lift p)= -Strip.imShift p.β:=by simp [lift,raw,fourth]
private theorem phases (c:ℝ):Complex.exp (Strip.imShift c)+(Complex.exp (Strip.imShift c))⁻¹=2*(Real.cos c:ℂ):=by
  rw [Complex.ofReal_cos,Complex.cos];simp only [Strip.imShift,neg_mul,Complex.exp_neg];ring
private theorem quad {e:ℂ}(y:ℂ)(c:ℝ)(hy:y+y⁻¹=2*(c:ℂ))(ny:y≠0):
    (1-I*y*e)*(1-I*y⁻¹*e)=1-e^2-2*e*(c:ℂ)*I:=by
  calc
    _=1-I*e*(y+y⁻¹)+I^2*(y*y⁻¹)*e^2:=by ring
    _=_:=by rw [hy,Complex.I_sq,mul_inv_cancel₀ ny];ring
theorem kernel_mobius (p:Region)(z:ℂ):kernel (lift p) (Complex.exp z)=chi p z:=by
  let e:=Complex.exp z;let x:=Complex.exp (Strip.imShift p.α);let y:=Complex.exp (Strip.imShift p.β)
  have en:e≠0:=Complex.exp_ne_zero _;have xn:x≠0:=Complex.exp_ne_zero _;have yn:y≠0:=Complex.exp_ne_zero _
  obtain ⟨p0,p1,p2,p3⟩:=four_values p
  unfold kernel;rw [p0,p1,p2,p3,neg_neg,Complex.exp_neg,Complex.exp_neg]
  change ((1-I*y*e)*(1-I*y⁻¹*e))/((1+I*x⁻¹*e)*(1+I*x*e))=_
  have sy:1-e^2= -2*e*Complex.sinh z:=by unfold Complex.sinh;rw [Complex.exp_neg];change 1-e^2= -2*e*((e-e⁻¹)/2);field_simp [en];ring
  have D:(1+I*x⁻¹*e)*(1+I*x*e)=1-e^2+2*e*(a p:ℂ)*I:=by
    calc
      _=1+I*e*(x+x⁻¹)+I^2*(x*x⁻¹)*e^2:=by ring
      _=_:=by change 1+I*e*((Complex.exp (Strip.imShift p.α))+(Complex.exp (Strip.imShift p.α))⁻¹)+I^2*(x*x⁻¹)*e^2=_;rw [phases p.α,Complex.I_sq,mul_inv_cancel₀ xn];unfold a;ring
  rw [quad (e:=e) y (b p) (phases p.β) yn,D,sy]
  have n: -2*e*Complex.sinh z-2*e*(b p:ℂ)*I=(-2*e)*pole (b p) z:=by unfold pole;ring
  have d: -2*e*Complex.sinh z+2*e*(a p:ℂ)*I=(-2*e)*pole (-a p) z:=by unfold pole;push_cast;ring
  rw [n,d,mul_div_mul_left _ _ (mul_ne_zero (by norm_num) en)];rfl
theorem sa_of (z:ℂ):sa z.re (-z.im)=z:=by apply Complex.ext <;>simp [sa,Complex.mul_re,Complex.mul_im]
theorem sa_im (s q:ℝ):(sa s q).im= -q:=by simp [sa,Complex.mul_im]
private theorem sinh_sa (s q:ℝ):Complex.sinh (sa s q)=((Real.sinh s*Real.cos q:ℝ):ℂ)-((Real.cosh s*Real.sin q:ℝ):ℂ)*I:=by
  simp only [sa,Complex.sinh_sub,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.ofReal_mul,Complex.ofReal_sinh,Complex.ofReal_cosh,Complex.ofReal_cos,Complex.ofReal_sin];ring
private theorem cosh_sa (s q:ℝ):Complex.cosh (sa s q)=((Real.cosh s*Real.cos q:ℝ):ℂ)-((Real.sinh s*Real.sin q:ℝ):ℂ)*I:=by
  simp only [sa,Complex.cosh_sub,Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.ofReal_mul,Complex.ofReal_sinh,Complex.ofReal_cosh,Complex.ofReal_cos,Complex.ofReal_sin];ring
theorem pole_re (c s q:ℝ):(pole c (sa s q)).re=Real.sinh s*Real.cos q:=by simp [pole,sinh_sa,Complex.mul_re,Complex.sinh_ofReal_re,Complex.cos_ofReal_re]
theorem pole_im (c s q:ℝ):(pole c (sa s q)).im=c-Real.cosh s*Real.sin q:=by simp [pole,sinh_sa,Complex.mul_im,Complex.sin_ofReal_re];ring
theorem pole_regular {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):pole (b p) (sa s q)≠0 ∧ pole (-a p) (sa s q)≠0:=by
  have r:=sin_range h;have c:=Real.cos_pos_of_mem_Ioo (angles h)
  have V(c':ℝ)(n:c'≠Real.sin q):pole c' (sa s q)≠0:=by
    intro E;have R:=congrArg Complex.re E;rw [pole_re,Complex.zero_re] at R
    have ss:s=0:=Real.sinh_eq_zero.mp ((mul_eq_zero.mp R).resolve_right c.ne')
    subst s;have U:=congrArg Complex.im E;rw [pole_im,Real.cosh_zero,one_mul,Complex.zero_im] at U;exact n (sub_eq_zero.mp U)
  exact ⟨V _ r.2.ne',V _ r.1.ne⟩
theorem chi_im (p:Region)(s q:ℝ):(chi p (sa s q)).im=Real.sinh s*Real.cos q*(a p+b p)/Complex.normSq (pole (-a p) (sa s q)):=by
  rw [chi,Complex.div_im,pole_im,pole_im,pole_re,pole_re,←sub_div];congr 1;ring
theorem cut {p:Region}{z:ℂ}(w:window p z): -chi p z∈Complex.slitPlane:=by
  let s:=z.re;let q:= -z.im;have E:sa s q=z:=sa_of z;rw [←E]
  have h:allowed p q:=w;obtain ⟨_,de⟩:=pole_regular h s
  have sr:=sin_range h;have cp:=sumpos p
  by_cases e:s=0
  · left;rw [e,Complex.neg_re,chi,Complex.div_re,pole_re,pole_re,pole_im,pole_im,Real.sinh_zero,Real.cosh_zero]
    simp only [zero_mul,zero_div,zero_add,one_mul]
    have d:0<Complex.normSq (pole (-a p) (sa 0 q)):=Complex.normSq_pos.mpr (e ▸ de)
    apply neg_pos.mpr;apply div_neg_of_neg_of_pos _ d;exact mul_neg_of_pos_of_neg (by linarith [sr.2]) (by linarith [sr.1])
  · right;rw [Complex.neg_im,neg_ne_zero,chi_im]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (fun H=>e (Real.sinh_eq_zero.mp H)) (Real.cos_pos_of_mem_Ioo (angles h)).ne') cp.ne') (Complex.normSq_pos.mpr de).ne'
theorem part_im (c s q:ℝ):(Complex.cosh (sa s q)/pole c (sa s q)).im=
    Real.cos q*(Real.sin q-Real.cosh s*c)/Complex.normSq (pole c (sa s q)):=by
  rw [Complex.div_im,pole_re,pole_im,←sub_div];congr 1
  rw [cosh_sa];simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_sub,Complex.sub_re,Complex.mul_re,sub_zero]
  linear_combination (Real.sin q*Real.cos q)*(Real.cosh_sq_sub_sinh_sq s)
theorem dissipative {p:Region}{z:ℂ}(w:window p z):0< -(coeff p z).im:=by
  let s:=z.re;let q:= -z.im;have h:allowed p q:=w;have e:sa s q=z:=sa_of z;rw [←e,coeff,Complex.sub_im,part_im,part_im]
  obtain ⟨u,d⟩:=pole_regular h s
  have r:=sin_range h;have c:=Real.cos_pos_of_mem_Ioo (angles h)
  have id (v:ℝ):Complex.normSq (pole v (sa s q))=TwistedFlavorDissipation.den v (Real.cosh s) (Real.sin q):=by
    rw [Complex.normSq_apply,pole_re,pole_im];unfold TwistedFlavorDissipation.den
    linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+((Real.sin q)^2-1)*(Real.cosh_sq_sub_sinh_sq s)
  simp only [id]
  exact TwistedFlavorDissipation.combined_positive (abs_a_le p) (abs_b_le p) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
    (Real.one_le_cosh _) c r.1 r.2 ((id _).symm ▸ Complex.normSq_pos.mpr u) ((id _).symm ▸ Complex.normSq_pos.mpr d)
#print axioms kernel_mobius
#print axioms cut
#print axioms dissipative
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent

