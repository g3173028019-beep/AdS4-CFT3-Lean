import AdS4CFT3.MellinWardBootstrap
/-! # Translation of the actual three masters to a common algebraic Ward chart
Integer Mellin coordinates are excluded only from this chart, not from
the meromorphic continuation. The later Ward certificate is algebraic
in the three independent masters and the contact unit. -/
namespace AdS4CFT3.MellinWardAlgebra
open MellinWard MellinGrid MellinShift MellinWardAnsatz MellinScalarTower MellinSpin
noncomputable section
def good (s:ℂ):=∀i:ℤ,s≠(i:ℂ)
theorem greg {s:ℂ} (h:good s) : Regular s:=by
  intro m;convert h (2*(m:ℤ)+1) using 2;unfold p pole;push_cast;rfl
theorem gshift {s:ℂ} (h:good s) (i:ℤ):good (s+(i:ℂ)):=by intro j he;apply h (j-i);push_cast;linear_combination he
theorem gne {s:ℂ} (h:good s) (i:ℤ):s+(i:ℂ)≠0:=by intro he;apply h (-i);push_cast;linear_combination he
def down (s:ℂ):ℕ→ℂ
  | 0=>1
  | 1=>(s-1)/(s-2)
  | _=>(s-1)*(s-3)/((s-2)*(s-4))
def up (u:ℂ):ℕ→ℂ
  | 0=>1
  | 1=>u/(u+1)
  | _=>u*(u+2)/((u+1)*(u+3))
theorem dn_one {s:ℂ}(hs:good s):fn (s-2)=down s 1*fn s:=by
  have h:s-2≠0:=by simpa [sub_eq_add_neg] using gne hs (-2)
  rw [fn,fn,downward (greg hs) h,down];ring
theorem up_one {s:ℂ}(hs:good s):fn (s+2)=up s 1*fn s:=by
  have h:s+1≠0:=by simpa using gne hs 1
  rw [fn,fn,upward (greg (by simpa using gshift hs 2)) h,up];ring
theorem dn_two {s:ℂ}(hs:good s):fn (s-4)=down s 2*fn s:=by
  rw [show s-4=s-2-2 by ring,dn_one (by simpa [sub_eq_add_neg] using gshift hs (-2)),dn_one hs]
  norm_num only [down]
  have hb:s-2≠0:=by simpa [sub_eq_add_neg] using gne hs (-2)
  have hc:s-4≠0:=by simpa [sub_eq_add_neg] using gne hs (-4)
  rw [show s-2-2=s-4 by ring];simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem up_two {s:ℂ}(hs:good s):fn (s+4)=up s 2*fn s:=by
  rw [show s+4=s+2+2 by ring,up_one (by simpa using gshift hs 2),up_one hs]
  norm_num only [up]
  have hb:s+1≠0:=by simpa using gne hs 1
  have hc:s+3≠0:=by simpa using gne hs 3
  rw [show s+2+1=s+3 by ring];simp only [div_eq_mul_inv,mul_inv_rev];ring

def v (s w x e:ℂ):=w*(x+e/2)/s
def g (s w x e:ℂ):=((-s^2+2*s+2*w^2)/(s*(s+2)))*x+
  e*((s^2+w^2)/s/2-(s^2+4*s+w^2)/(s+2)/4)
def tensor (s t u X Y Z e:ℂ):Quad ℂ:=
  let Vs:=v s (t-u) X e;let Vt:=v t (s-u) Y e;let Vu:=v u (t-s) Z e
  ⟨-X+g s (t-u) X e-e*s/2,
   4*(X+Z)-4*(Vs+Vu)+e*(8-2*t),
   4*(X+Y)+4*(Vs+Vt)+e*(8-2*u),
   -Z+g u (t-s) Z e-e*u/2,
   4*(Y+Z)-4*(Vt-Vu)+e*(8-2*s),
   -Y+g t (s-u) Y e-e*t/2⟩
def shifted (s t u X Y Z e:ℂ) (m n:ℕ):Quad ℂ:=tensor (s-2*m) (t-2*n) (u+2*(m+n))
  (down s m*X) (down t n*Y) (up u (m+n)*Z) e

theorem relate (l s t u:ℂ) (h:s+t+u=4): shape (phys l) fn s t=tensor s t u (l*fn s) (l*fn t) (l*fn u) l :=by
  have hu:4-s-t=u:=by linear_combination -h
  unfold shape tensor;rw [hu];simp only [phys,vbar,v,gbar,g];congr 1 <;>ring
def alg₀ (s t u b X Y Z e:ℂ):=
  let M:=shifted s t u X Y Z e
  a00 s t b (M 0 0)+r10 s u*a10 s t b (M 1 0)+r20 s u*a20 s t b (M 2 0)+r11 s t u*a11 s t b (M 1 1)
def alg₁ (s t u b X Y Z e:ℂ):=
  let M:=shifted s t u X Y Z e
  b00 s t b (M 0 0)+r10 t u*b01 s t b (M 0 1)+r20 t u*b02 s t b (M 0 2)-
    r10 s u*a10 s t b (M 1 0)-2*r11 s t u*a11 s t b (M 1 1)-r20 s u*a20 s t b (M 2 0)
theorem reduce (l s t u b:ℂ) (h:s+t+u=4) (hs:good s) (ht:good t) (hu:good u) :
    ward₀ (shape (phys l) fn) s t b=alg₀ s t u b (l*fn s) (l*fn t) (l*fn u) l ∧
    ward₁ (shape (phys l) fn) s t b=alg₁ s t u b (l*fn s) (l*fn t) (l*fn u) l :=by
  have e00:shape (phys l) fn s t=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 0 0:=by
    rw [relate l s t u (by linear_combination h),shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  have e10:shape (phys l) fn (s-2) t=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 1 0:=by
    rw [relate l (s-2) t (u+2) (by linear_combination h),dn_one hs,up_one hu,shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  have e01:shape (phys l) fn s (t-2)=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 0 1:=by
    rw [relate l s (t-2) (u+2) (by linear_combination h),dn_one ht,up_one hu,shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  have e11:shape (phys l) fn (s-2) (t-2)=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 1 1:=by
    rw [relate l (s-2) (t-2) (u+4) (by linear_combination h),dn_one hs,dn_one ht,up_two hu,shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  have e20:shape (phys l) fn (s-4) t=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 2 0:=by
    rw [relate l (s-4) t (u+4) (by linear_combination h),dn_two hs,up_two hu,shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  have e02:shape (phys l) fn s (t-4)=shifted s t u (l*fn s) (l*fn t) (l*fn u) l 0 2:=by
    rw [relate l s (t-4) (u+4) (by linear_combination h),dn_two ht,up_two hu,shifted]
    norm_num [down,up] <;>congr 1 <;>ring
  unfold ward₀ ward₁ alg₀ alg₁;rw [show 4-s-t=u by linear_combination -h,e00,e10,e01,e11,e20,e02];exact ⟨rfl,rfl⟩
#print axioms reduce
end
end AdS4CFT3.MellinWardAlgebra
