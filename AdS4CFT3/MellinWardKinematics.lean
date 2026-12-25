import AdS4CFT3.MellinWardAlgebra
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! # External Mellin density shifts and the full crossing contact orbit
Gamma recurrence is checked on the generic sheet. At special points the
Ward equation is the continuation of its reduced form, not a literal
integral through an external-leg Gamma pole. -/
namespace AdS4CFT3.MellinWardKinematics
open MellinWard MellinWardAnsatz MellinWardAlgebra
noncomputable section
def kernel (s t u:ℂ):=(Complex.Gamma (1-s/2)*Complex.Gamma (1-t/2)*Complex.Gamma (1-u/2))^2
theorem once {s t u:ℂ} (hs:good s) (hu:good u) :
    kernel (s-2) t (u+2)=r10 s u*kernel s t u :=by
  have hn:1-s/2≠0:=by intro e;apply hs 2;push_cast;linear_combination -2*e
  have hnu:u≠0:=by simpa using hu 0
  have hz:-u/2≠0:=by exact div_ne_zero (neg_ne_zero.mpr hnu) (by norm_num)
  have gu:=Complex.Gamma_add_one (-u/2) hz
  rw [show -u/2+1=1-u/2 by ring] at gu
  rw [kernel,kernel,r10,show 1-(s-2)/2=(1-s/2)+1 by ring,Complex.Gamma_add_one _ hn,show 1-(u+2)/2= -u/2 by ring,gu]
  field_simp [hnu] <;>ring
theorem swap (s t u:ℂ):kernel s t u=kernel t s u:=by unfold kernel;ring
theorem other {s t u:ℂ}(ht:good t)(hu:good u):kernel s (t-2) (u+2)=r10 t u*kernel s t u:=by
  rw [swap s (t-2),once ht hu,swap t s]
theorem twice {s t u:ℂ} (hs:good s) (ht:good t) (hu:good u) :
    kernel (s-4) t (u+4)=r20 s u*kernel s t u ∧
    kernel (s-2) (t-2) (u+4)=r11 s t u*kernel s t u :=by
  have hs':good (s-2):=by simpa [sub_eq_add_neg] using gshift hs (-2)
  have hu':good (u+2):=by simpa using gshift hu 2
  constructor
  · rw [show s-4=s-2-2 by ring,show u+4=u+2+2 by ring,once hs' hu',once hs hu,r10,r10,r20]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  · rw [show u+4=u+2+2 by ring,other ht hu',once hs hu,r10,r10,r11]
    simp only [div_eq_mul_inv,mul_inv_rev];ring

structure Aff where
  a:ℂ
  s:ℂ
  t:ℂ
  u:ℂ
def aff (p:Aff) (s t u:ℂ):=p.a+p.s*s+p.t*t+p.u*u

/-- Within each of the two permutation orbits x² and xy, a crossing contact
coefficient is affine and has to be invariant under the stabilizer. This
leaves exactly two affine parameters per orbit on s+t+u=4. -/
theorem invariant_iff (q:Aff) :
  (∀s t u:ℂ,s+t+u=4→aff q s t u=aff q s u t) ↔ q.t=q.u :=by
  constructor
  · intro h;have H:=h 3 1 0 (by norm_num);simp only [aff] at H;linear_combination H
  · intro h s t u _;unfold aff;rw [h];ring
theorem orbit (q:Aff) (hq:∀s t u:ℂ,s+t+u=4→aff q s t u=aff q s u t)
    (s t u:ℂ) (h:s+t+u=4):aff q s t u=(q.a+4*q.u)+(q.s-q.u)*s :=by
  rw [aff,(invariant_iff q).1 hq];linear_combination q.u*h

theorem all_contacts (f g:Aff)
    (hf:∀s t u:ℂ,s+t+u=4→aff f s t u=aff f s u t)
    (hg:∀s t u:ℂ,s+t+u=4→aff g s t u=aff g s u t) :
    ∃a b c d:ℂ,∀s t u x y z:ℂ,s+t+u=4→
      aff f s t u*x^2+aff f u t s*y^2+aff f t s u*z^2+
      aff g t s u*x*y+aff g u s t*x*z+aff g s u t*y*z=
      polyTerm ⟨0,0,0,a,b,c,d⟩ s t u x y z:=by
  refine ⟨f.a+4*f.u,g.a+4*g.u,f.s-f.u,g.s-g.u,?_⟩;intro s t u x y z h
  rw [orbit f hf s t u h,orbit f hf u t s (by linear_combination h),orbit f hf t s u (by linear_combination h),
    orbit g hg t s u (by linear_combination h),orbit g hg u s t (by linear_combination h),orbit g hg s u t (by linear_combination h),polyTerm]
  ring
#print axioms twice
#print axioms all_contacts
end
end AdS4CFT3.MellinWardKinematics
