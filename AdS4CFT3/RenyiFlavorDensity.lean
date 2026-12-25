import AdS4CFT3.RenyiFlavorHat
/-! # Exact two-vertex expansion of the minimax density and phase-weighted density -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Set
variable (p:Trial)
abbrev l:ℝ:= -1/p.b
abbrev m:ℝ:= -1/p.a
abbrev n:ℝ:=1/p.c
abbrev r:ℝ:=1/p.d
def H₁:ℝ:=1/(p.a*(p.b+p.c)*(p.b+p.d))
def H₂:ℝ:=1/(p.c*(p.a+p.d)*(p.b+p.d))
def basis₁:=hat (l p) (m p) (n p)
def basis₂:=hat (m p) (n p) (r p)
lemma endpoints:leftY p (l p)=0 ∧ leftY p (m p)=H₁ p ∧ midY p (m p)=H₁ p ∧
    midY p (n p)=H₂ p ∧ rightY p (n p)=H₂ p ∧ rightY p (r p)=0:=by
  have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
  have h:=ends p
  have h1:2*p.a-w p=(p.a+p.c)*(p.a+p.d):=by unfold w;nlinarith only [show p.a*(p.a+p.b+p.c+p.d)=p.a*2 by rw [p.sum]]
  have h2:2*p.c+w p=(p.a+p.c)*(p.b+p.c):=by unfold w;nlinarith only [show p.c*(p.a+p.b+p.c+p.d)=p.c*2 by rw [p.sum]]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold leftY l;rw [show 1+p.b*(-1/p.b)=0 by field_simp [b.ne'] <;> ring,zero_div]
  · unfold leftY m H₁;rw [h.1];field_simp [a.ne',(sub_pos.mpr p.ab).ne',(add_pos b c).ne',(add_pos b d).ne'] <;> ring
  · unfold midY m H₁
    rw [show 2+w p*(-1/p.a)=(2*p.a-w p)/p.a by field_simp [a.ne'] <;> ring,h1]
    unfold K;field_simp [a.ne',(add_pos a c).ne',(add_pos a d).ne',(add_pos b c).ne',(add_pos b d).ne'] <;> ring
  · unfold midY n H₂
    rw [show 2+w p*(1/p.c)=(2*p.c+w p)/p.c by field_simp [c.ne'] <;> ring,h2]
    unfold K;field_simp [c.ne',(add_pos a c).ne',(add_pos a d).ne',(add_pos b c).ne',(add_pos b d).ne'] <;> ring
  · unfold rightY n H₂;rw [h.2.1];field_simp [c.ne',(sub_pos.mpr p.cd).ne',(add_pos a d).ne',(add_pos b d).ne'] <;> ring
  · simp [rightY,r,d.ne']
lemma phase_ends:midZ p (m p)= -p.b*H₁ p ∧ midZ p (n p)=p.d*H₂ p:=by
  have a:=p.pb.trans p.ab;have c:=p.pd.trans p.cd
  have h:=endpoints p
  have h1:1+p.a*m p=0:=by unfold m;field_simp [a.ne'];ring
  have h2:1-p.c*n p=0:=by simp [n,c.ne']
  have hL:=(mid_factors p (m p)).1
  have hR:=(mid_factors p (n p)).2
  rw [h1,h.2.2.1,mul_zero,zero_div] at hL
  rw [h2,h.2.2.2.1,mul_zero,zero_div] at hR
  constructor <;> linarith
def Affine(f:ℝ→ℝ):Prop:=∃ A B:ℝ,∀x,f x=A+B*x
lemma interpolate {f:ℝ→ℝ}(hf:Affine f){a b:ℝ}(h:a<b)(x:ℝ):
    f x=f a*((b-x)/(b-a))+f b*((x-a)/(b-a)):=by
  obtain ⟨A,B,he⟩:=hf;rw [he,he,he];field_simp [(sub_pos.mpr h).ne'] <;> ring
lemma affineL:Affine (leftY p):=⟨1/D p (-p.b),p.b/D p (-p.b),fun x=>by unfold leftY;ring⟩
lemma affineR:Affine (rightY p):=⟨1/D p p.d,-p.d/D p p.d,fun x=>by unfold rightY;ring⟩
lemma affineY:Affine (midY p):=⟨2/K p,w p/K p,fun x=>by unfold midY;ring⟩
lemma affineZ:Affine (midZ p):=⟨-w p/K p,e p/K p,fun x=>by unfold midZ;ring⟩
theorem vertices(x:ℝ):density p x=H₁ p*basis₁ p x+H₂ p*basis₂ p x ∧
    density p x*phase p x=(-p.b*H₁ p)*basis₁ p x+(p.d*H₂ p)*basis₂ p x:=by
  obtain ⟨o₁,o₂,o₃⟩:=ordered p
  have ed:=endpoints p
  have ze:=phase_ends p
  by_cases h0:x< -1/p.b
  · have ha:=hat_out o₁ o₂ (Or.inl h0.le)
    have hb:=hat_out o₂ o₃ (Or.inl (h0.trans o₁).le)
    simp only [density,if_pos h0,basis₁,basis₂,ha,hb,zero_mul,mul_zero,add_zero,and_self]
  have hx:l p≤x:=le_of_not_gt h0
  by_cases h1:x< -1/p.a
  · have ha:=hat_left o₁ o₂ hx h1.le
    have hb:=hat_out o₂ o₃ (Or.inl h1.le)
    have hy:=interpolate (affineL p) o₁ x;rw [ed.1,ed.2.1] at hy
    simp only [density,phase,basis₁,basis₂,if_neg h0,if_pos h1,ha,hb,mul_zero,add_zero]
    constructor <;> linarith only [hy,show p.b*(leftY p x)=p.b*(0*((m p-x)/(m p-l p))+H₁ p*((x-l p)/(m p-l p))) by rw [←hy]]
  have h1':m p≤x:=le_of_not_gt h1
  by_cases h2:x≤1/p.c
  · have ha:=hat_right o₁ o₂ h1' h2
    have hb:=hat_left o₂ o₃ h1' h2
    have hy:=interpolate (affineY p) o₂ x;rw [ed.2.2.1,ed.2.2.2.1] at hy
    have hz:=interpolate (affineZ p) o₂ x;rw [ze.1,ze.2] at hz
    have hv:midY p x*midV p x=midZ p x:=by unfold midV;field_simp [(central_density p h1' h2).1.ne']
    simp only [density,phase,basis₁,basis₂,if_neg h0,if_neg h1,if_pos h2,ha,hb,hv]
    exact ⟨hy,hz⟩
  have h2':n p<x:=lt_of_not_ge h2
  by_cases h3:x≤1/p.d
  · have ha:=hat_out o₁ o₂ (Or.inr h2')
    have hb:=hat_right o₂ o₃ h2'.le h3
    have hy:=interpolate (affineR p) o₃ x;rw [ed.2.2.2.2.1,ed.2.2.2.2.2] at hy
    simp only [density,phase,basis₁,basis₂,if_neg h0,if_neg h1,if_neg h2,if_pos h3,ha,hb,mul_zero,zero_add]
    constructor <;> linarith only [hy,show p.d*rightY p x=p.d*(H₂ p*((r p-x)/(r p-n p))+0*((x-n p)/(r p-n p))) by rw [←hy]]
  have h3':r p<x:=lt_of_not_ge h3
  have ha:=hat_out o₁ o₂ (Or.inr h2');have hb:=hat_out o₂ o₃ (Or.inr h3')
  simp only [density,if_neg h0,if_neg h1,if_neg h2,if_neg h3,basis₁,basis₂,ha,hb,zero_mul,mul_zero,add_zero,and_self]
end AdS4CFT3.Renyi.FlavorMatrix
