import AdS4CFT3.D4FluxThreeChargedLens444

/-! # All mixed charged triangles at the first non-extremal edge

Two incoming harmonics Xₐ=z₁ᵃ z₂ bar(z₃) and Y_b=z₁ᵇ z₃ bar(z₂)
carry independently variable nonzero Hopf charges a and b. Their
product overlaps the single outgoing holomorphic V=z₁^(a+b),
although its polynomial degree is four higher. The three angular
degrees a+2,b+2,a+b obey the strict triangle inequalities (a,b>0).
This is a genuinely charged fusion family, not the diagonal
neutral-source tower or an extremal product with a conjectural vertex. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedFusionTriangle
open HarmonicNorm Gravity MeasureTheory Real
open scoped ComplexConjugate
def x (a:ℕ):Row:=![a,1,0,0]
def y (b:ℕ):Row:=![b,0,1,0]
def negX:Row:=![0,0,1,0]
def negY:Row:=![0,1,0,0]
def v (t:ℕ):Row:=![t,0,0,0]
theorem charges (a b:ℕ):(weight (x a):ℤ)-weight negX=a ∧
    (weight (y b):ℤ)-weight negY=b ∧(weight (v (a+b)):ℤ)-weight (0:Row)=a+b :=by
  simp [x,y,v,negX,negY,weight,Fin.sum_univ_four]
theorem grade (k a b:ℕ):Allowed k (x a) negX ∧ Allowed k (y b) negY ∧ Allowed k (v (a+b)) 0 ↔
    k∣a ∧k∣b :=by
  simp only [Allowed,(charges a b).1,(charges a b).2.1,(charges a b).2.2]
  constructor
  · rintro ⟨A,B,_⟩;exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  · rintro ⟨A,B⟩
    have C:(k:ℤ)∣(a:ℤ):=by exact_mod_cast A
    have D:(k:ℤ)∣(b:ℤ):=by exact_mod_cast B
    exact ⟨C,D,dvd_add C D⟩
theorem balanced (a b:ℕ):x a+y b+(0:Row)=negX+negY+v (a+b) :=by
  funext i;fin_cases i <;>simp [x,y,v,negX,negY]
variable {k a b:ℕ} [NeZero k]
def inletX (K:k∣a ∧k∣b):Lens k→ℂ:=mixedMon (x a) negX ((grade k a b).mpr K).1
def inletY (K:k∣a ∧k∣b):Lens k→ℂ:=mixedMon (y b) negY ((grade k a b).mpr K).2.1
def outlet (K:k∣a ∧k∣b):Lens k→ℂ:=mixedMon (v (a+b)) 0 ((grade k a b).mpr K).2.2
def cin (d:ℕ):ℝ:=6*(d.factorial:ℝ)/(d+5).factorial
def cout (d:ℕ):ℝ:=6*(d.factorial:ℝ)/(d+3).factorial
theorem moments (a b:ℕ):
    moment (x a+negX)=cin a ∧ moment (y b+negY)=cin b ∧
    moment (v (a+b)+0)=cout (a+b) ∧moment (x a+y b+0)=cin (a+b) :=by
  simp [moment,multiFact,weight,x,y,v,negX,negY,cin,cout,Fin.sum_univ_four,Fin.prod_univ_four,
    Nat.add_assoc,add_comm,add_left_comm]
theorem lens_measure (K:k∣a ∧ k∣b):
    (∫s,inletX K s*conj (inletX K s) ∂lensProbability k)=(cin a:ℂ) ∧
    (∫s,inletY K s*conj (inletY K s) ∂lensProbability k)=(cin b:ℂ) ∧
    (∫s,outlet K s*conj (outlet K s) ∂lensProbability k)=(cout (a+b):ℂ) ∧
    (∫s,inletX K s*inletY K s*conj (outlet K s) ∂lensProbability k)=(cin (a+b):ℂ) :=by
  simp only [inletX,inletY,outlet,D4FluxThreeChargedLens444.diagonal,(moments a b).1,
    (moments a b).2.1,(moments a b).2.2.1,true_and]
  simp_rw [D4FluxThreeChargedLens444.multiply]
  rw [mixed_gram,if_pos (balanced a b),(moments a b).2.2.2]
theorem out_pos (t:ℕ):0<cout t:=by unfold cout;positivity
theorem in_pos (t:ℕ):0<cin t:=by unfold cin;positivity
def unitAngular (a b:ℕ):ℝ:=cin (a+b)/(sqrt (cin a)*sqrt (cin b)*sqrt (cout (a+b)))
theorem unit_squared (a b:ℕ):unitAngular a b^2=cin (a+b)^2/(cin a*cin b*cout (a+b)):=by
  rw [unitAngular,div_pow,mul_pow,mul_pow,sq_sqrt (in_pos a).le,sq_sqrt (in_pos b).le,
    sq_sqrt (out_pos _).le]
def prod₃ (t:ℝ):ℝ:=(t+1)*(t+2)*(t+3)
def prod₅ (t:ℝ):ℝ:=prod₃ t*(t+4)*(t+5)
theorem products (t:ℕ):cin t=6/prod₅ t ∧cout t=6/prod₃ t :=by
  have p:(t.factorial:ℝ)≠0:=by positivity
  unfold cin cout prod₅ prod₃
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  constructor <;>field_simp [p] <;>ring
/-- Explicit rational squared angular projection; its k independence
is intrinsic to probability normalization, not to the four-dimensional
Newton coupling. -/
theorem normalized (a b:ℕ):
    unitAngular a b^2=prod₅ a*prod₅ b*prod₃ (a+b)/(6*prod₅ (a+b)^2) :=by
  rw [unit_squared,(products a).1,(products b).1,(products _).1,(products _).2]
  push_cast
  have p (t:ℝ) (T:0≤t):0<prod₃ t:=by unfold prod₃;positivity
  have q (t:ℝ) (T:0≤t):0<prod₅ t:=by unfold prod₅;have:=p t T;positivity
  field_simp [(q a (by positivity)).ne',(q b (by positivity)).ne',
    (q ((a:ℝ)+b) (by positivity)).ne',(p ((a:ℝ)+b) (by positivity)).ne'] <;>ring
theorem fixture:unitAngular 2 2^2=35/36 :=by rw [normalized];norm_num [prod₃,prod₅]
end AdS4CFT3.D4FluxChargedFusionTriangle
#print axioms AdS4CFT3.D4FluxChargedFusionTriangle.lens_measure
#print axioms AdS4CFT3.D4FluxChargedFusionTriangle.normalized
