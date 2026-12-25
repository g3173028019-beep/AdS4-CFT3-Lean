import AdS4CFT3.MellinEvenKKTomography
/-! # All-twist angular support of the D⁶R⁴ mixed local Mellin contact

In centered physical t/u coordinates, the normalized degree-seven 11D
vertex has Y₁₁ angular degree four. Any v⁶ term in a finite-radius fit
therefore comes solely from total-degree-at-most-six curvature and is
constant in the Mellin energy s. Ward on the first shell removes this
constant everywhere. No values of the curvature/Wilson coefficients
are needed, and this does not perform higher-twist descendant subtraction. -/
namespace AdS4CFT3.MellinEvenKKAllShell
open Finset MellinWard MellinR4Vertex MellinD6MixedWard MellinEvenKKWard MellinEvenKKThreshold
open MellinEvenKKTomography
noncomputable section
def center (k:ℕ)(s:ℂ):=(p (k+1)+2-s)/2
def raw (k:ℕ)(M:Amp)(s v:ℂ):=MellinRCurrent.R (M s (center k s+2*v))
def symbol (s t u:ℂ):Quad ℂ:=times (s*t*u)
  ⟨(t*u)^2,2*(t*u)*(s*t),2*(t*u)*(s*u),(s*t)^2,2*(s*t)*(s*u),(s*u)^2⟩
theorem symbol_tensor (s t u x y z:ℂ):eval (symbol s t u) x y z=s*t*u*(t*u*x+s*t*y+s*u*z)^2:=by
  simp only [eval,symbol,times];ring
theorem symbol_project (s v:ℂ):MellinRCurrent.R (symbol s (-s/2+2*v) (-s/2-2*v))=
    -s^7/36+16*s^5/9*v^2-64*s^3/3*v^4:=by
  simp only [MellinRCurrent.R,symbol,times];ring
/-- Angular coefficient of the general total-degree-six remainder in the
affine coordinates (s,v). Its s-degree is ≤6-j, not assumed to be zero. -/
def coef (a:ℕ→ℕ→ℂ)(s:ℂ)(j:ℕ):ℂ:=∑i∈range (7-j),a i j*s^i
def poly (a:ℕ→ℕ→ℂ)(s v:ℂ):ℂ:=∑j∈range 7,coef a s j*v^j
structure FlatLocal (k:ℕ)(M:Amp) where
  g : ℂ
  a : ℕ→ℕ→ℂ
  localFlat : ∀s v,raw k M s v=g*MellinRCurrent.R (symbol s (-s/2+2*v) (-s/2-2*v))+poly a s v
  bose : ∀s t,M s (p (k+1)+2-s-t)=swap (M s t)
def q₀ (g:ℂ)(a:ℕ→ℕ→ℂ)(s:ℂ):=coef a s 0-g*s^7/36
def q₂ (g:ℂ)(a:ℕ→ℕ→ℂ)(s:ℂ):=coef a s 2+16*g*s^5/9
def q₄ (g:ℂ)(a:ℕ→ℕ→ℂ)(s:ℂ):=coef a s 4-64*g*s^3/3
theorem even {k:ℕ}{M:Amp}(F:FlatLocal k M)(s v:ℂ):raw k M s (-v)=raw k M s v:=by
  rw [raw,show center k s+2*(-v)=p (k+1)+2-s-(center k s+2*v) by unfold center;ring,F.bose,raw]
  simp only [MellinRCurrent.R,swap];ring
theorem sixth (a:ℕ→ℕ→ℂ)(s:ℂ):coef a s 6=a 0 6:=by norm_num [coef,Finset.sum_range_succ]
theorem shape {k:ℕ}{M:Amp}(F:FlatLocal k M)(s v:ℂ):
    raw k M s v=q₀ F.g F.a s+q₂ F.g F.a s*v^2+q₄ F.g F.a s*v^4+F.a 0 6*v^6:=by
  have a:=F.localFlat s v;have b:=F.localFlat s (-v)
  rw [even F s v] at b
  linear_combination (norm:=(norm_num only [symbol_project,poly,Finset.sum_range_succ,Finset.sum_range_zero,sixth,q₀,q₂,q₄,Nat.reduceAdd] <;>ring)) (a+b)/2
theorem first (k:ℕ)(M:Amp)(v:ℂ):raw k M (p (k+1)) v=MellinRCurrent.R (sh k M v):=by
  unfold raw center
  rw [show (p (k+1)+2-p (k+1))/2=1 by ring]
  rfl
theorem noSix {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M):F.a 0 6=0:=by
  let s:=p (k+1)
  have e (v:ℂ):q₀ F.g F.a s+q₂ F.g F.a s*v^2+q₄ F.g F.a s*v^4+F.a 0 6*v^6=
      C.loc.PY.coeff 0+C.loc.PY.coeff 2*v^2+C.loc.PY.coeff 4*v^4:=
    (shape F s v).symm.trans ((first k M v).trans (MellinEvenKKLocality.continuous_selection k C.loc C.ward (rcont C) v))
  have h:=e 0;have i:=e 1;have j:=e 2;have z:=e 3
  linear_combination (-10*h+15*i-6*j+z)/360
theorem all_energy {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(s v:ℂ):
    raw k M s v=q₀ F.g F.a s+q₂ F.g F.a s*v^2+q₄ F.g F.a s*v^4:=by
  rw [shape F,noSix F C,zero_mul,add_zero]
#print axioms symbol_project
#print axioms all_energy
end
end AdS4CFT3.MellinEvenKKAllShell
