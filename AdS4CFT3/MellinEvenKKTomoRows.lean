import AdS4CFT3.MellinEvenKKData
/-! # Reflected Ward identity and the missing scalar Barnes moment

On every first common shell p≥6 the reflected even part of the polynomial
Ward identity has only four coefficients. Their exact linear combination fixes
even the constant Y₁₁ coefficient from the two surviving superprimary-spin
responses. The endpoint p=4 uses the neighboring chart, treated separately. -/
namespace AdS4CFT3.MellinEvenKKTomoRows
open MellinD6MixedWard MellinEvenKKThreshold MellinEvenKKLocality
noncomputable section
def row₀ (h:ℂ)(c:Fin 8→ℂ):ℂ:=
  -2*h*(4*h^2+5*h+2)*c 0-4*h*(h+1)^2*(c 1+c 2+c 3+c 4+c 5)
def row₂ (h:ℂ)(c:Fin 8→ℂ):ℂ:=
  -2*(4*h+3)*c 0-4*(h+1)*(4*h+3)*c 1-
  2*(4*h^3+17*h^2+24*h+8)*c 2-4*(3*h^3+15*h^2+18*h+5)*c 3-
  4*(6*h^3+24*h^2+25*h+6)*c 4-4*(10*h^3+35*h^2+33*h+7)*c 5
def row₄ (h:ℂ)(c:Fin 8→ℂ):ℂ:=
  -2*(4*h+7)*c 2-4*(h+2)*(4*h+5)*c 3-2*(4*h^3+29*h^2+70*h+40)*c 4-
  20*(h^3+8*h^2+15*h+7)*c 5
def row₆ (h:ℂ)(c:Fin 8→ℂ):ℂ:=
  -2*(4*h+11)*c 4-4*(h+3)*(4*h+7)*c 5
theorem rows (h:ℂ)(a:Fin 4→ℂ)(c:Fin 8→ℂ)(hi:c 6=0 ∧ c 7=0)
    (eq:∀v,JH h (xp a) (yp c) v=0):
    row₀ h c=0 ∧ row₂ h c=0 ∧ row₄ h c=0 ∧ row₆ h c=0:=by
  have e (w:ℂ):row₀ h c+w^2*row₂ h c+w^4*row₄ h c+w^6*row₆ h c=0:=by
    linear_combination (norm:=(simp only [JH,xp,yp,row₀,row₂,row₄,row₆,hi.1,hi.2] <;>ring))
      eq (1+w)+eq (1-w)
  have f:=e 0;have g:=e 1;have u:=e 2;have w:=e 3
  exact ⟨by linear_combination f,
    by linear_combination (-245*f+270*g-27*u+2*w)/180,
    by linear_combination (28*f-39*g+12*u-w)/72,
    by linear_combination (-10*f+15*g-6*u+w)/360⟩
theorem pos {n:ℕ}(a b:ℕ)(hb:0<b): (a:ℂ)*H n+b≠0:=by
  intro e
  have z:=congrArg Complex.re e
  norm_num [H,Complex.div_re,Complex.mul_re] at z
  have h':0<(b:ℝ):=by exact_mod_cast hb
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) n)]
theorem hne {n:ℕ}(hn:0<n):H n≠0:=by unfold H;exact div_ne_zero (by exact_mod_cast hn.ne') (by norm_num)
def scalarRow (h:ℂ)(c:Fin 8→ℂ):ℂ:=(4*h+5)*(4*h+7)*c 0-(h+1)^2*(4*h+7)*c 2+(h+1)^3*(3*h+5)*c 4
theorem scalar {n:ℕ}(hn:0<n)(a:Fin 4→ℂ)(c:Fin 8→ℂ)(hi:c 6=0 ∧ c 7=0)
    (eq:∀v,JH (H n) (xp a) (yp c) v=0):scalarRow (H n) c=0:=by
  let h:=H n
  obtain ⟨r₀,r₂,r₄,r₆⟩:=rows h a c hi eq
  have t: (2*h*(2*h+1)^2*(4*h+3))*scalarRow h c=0:=by
    linear_combination (norm:=(unfold scalarRow row₀ row₂ row₄ row₆ <;>ring))
      -(4*h+3)*(4*h+5)*(4*h+7)*r₀+h*(h+1)*(4*h+5)*(4*h+7)*r₂-
      h*(h+1)*(3*h^2+5*h+1)*(4*h+7)*r₄+h*(h+1)*(15*h^4+60*h^3+76*h^2+33*h+5)*r₆
  exact (mul_eq_zero.mp t).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hne hn))
    (pow_ne_zero 2 (by exact_mod_cast pos (n:=n) 2 1 (by decide)))) (by exact_mod_cast pos (n:=n) 4 3 (by decide)))
theorem combine {a b:ℂ}(u:a≠0)(w:b≠0)(p q c d:ℂ):
    (p*b*c-q*d)/(a*b)=p/a*c-q/(a*b)*d:=by field_simp [u,w] <;>ring
theorem constant {n:ℕ}(hn:0<n){M:Amp}(D:Local (tag n M))(W:Input n M):
    D.PY.coeff 0=(H n+1)^2/(4*H n+5)*D.PY.coeff 2-
      (H n+1)^3*(3*H n+5)/((4*H n+5)*(4*H n+7))*D.PY.coeff 4:=by
  let a:Fin 4→ℂ:=fun i=>D.PX.coeff (2*i.val)
  let c:Fin 8→ℂ:=fun i=>D.PY.coeff i
  have x:(fun u=>(sh n M u).xx)=xp a:=funext fun u=>(forms D u).1
  have y:(fun u=>(sh n M u).xy)=yp c:=funext fun u=>(forms D u).2.1
  have t (v:ℂ)(g:Regular n v):JH (H n) (xp a) (yp c) v=0:=by rw [←x,←y];exact equation W v g
  have z:=scalar hn a c (highest n a c t) (everywhere n a c t)
  change scalarRow (H n) c=0 at z
  have u:4*H n+5≠0:=by exact_mod_cast pos (n:=n) 4 5 (by decide)
  have w:4*H n+7≠0:=by exact_mod_cast pos (n:=n) 4 7 (by decide)
  change c 0=_*c 2-_*c 4
  calc
    c 0=((H n+1)^2*(4*H n+7)*c 2-(H n+1)^3*(3*H n+5)*c 4)/((4*H n+5)*(4*H n+7)):=by
      apply (eq_div_iff (mul_ne_zero u w)).2
      unfold scalarRow at z;linear_combination z
    _=_:=combine u w _ _ _ _
#print axioms constant
end
end AdS4CFT3.MellinEvenKKTomoRows
