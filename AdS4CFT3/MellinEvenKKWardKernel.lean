import AdS4CFT3.MellinEvenKKLocality
/-! # Uniqueness of the Bose-even component from the homogeneous Ward recurrence

At every p>4 the difference operator propagates zeros along an infinite,
nondegenerate real lattice. Thus it has no polynomial kernel, regardless
of polynomial degree. No asymptotic boundary condition is required. -/
namespace AdS4CFT3.MellinEvenKKWardKernel
open MellinEvenKKThreshold Polynomial
noncomputable section
theorem grid {n:ℕ}(hn:0<n)(Z:ℂ→ℂ)(q:∀v,JH (H n) Z (fun _=>0) v=0)(k:ℕ):
    Z (H n+1+k)=0:=by
  let h:=H n
  have chk (i:ℕ):2*(2*h+1+i)^2*(2*h+i)≠0:=by
    rw [show 2*h=(n:ℂ) by unfold h H;ring]
    have x:(n:ℂ)+1+i≠0:=by exact_mod_cast (show n+1+i≠0 by omega)
    have y:(n:ℂ)+i≠0:=by exact_mod_cast (show n+i≠0 by omega)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ x)) y
  have step (i:ℕ):2*(2*h+1+i)^2*(2*h+i)*Z (h+1+i)=
      (i:ℂ)*(2*h+i)*(4*h+4*i)*Z (h+i)-2*i*((i:ℂ)-1)^2*Z (h-1+i):=by
    have r:=q (h+1+i)
    change JH h Z _ (h+1+i)=0 at r
    simp only [JH,add_zero,mul_zero,show h+1+i-1=h+i by ring,show h+1+i-2=h-1+i by ring] at r
    linear_combination -r
  have fire (i:ℕ)(a:i=0 ∨ Z (h+i)=0)(b:i=0 ∨ i=1 ∨ Z (h-1+i)=0):Z (h+1+i)=0:=by
    have g:(i:ℂ)*(2*h+i)*(4*h+4*i)*Z (h+i)=0:=by rcases a with w|w;subst i;simp;rw [w,mul_zero]
    have f:2*(i:ℂ)*(i-1)^2*Z (h-1+i)=0:=by rcases b with w|w|w;subst i;simp;subst i;simp;rw [w,mul_zero]
    have r:=step i;rw [g,f,sub_zero] at r;exact (mul_eq_zero.mp r).resolve_left (chk i)
  have base:=fire 0 (Or.inl rfl) (Or.inl rfl)
  change Z (h+1+k)=0
  induction k using Nat.twoStepInduction with
  | zero=>exact base
  | one=>
    apply fire 1 (Or.inr ?_) (Or.inr (Or.inl rfl))
    simpa only [Nat.cast_zero,add_zero,Nat.cast_one] using base
  | more k e f=>
    apply fire (k+2)
    · right;convert f using 2 <;>push_cast <;>ring
    · right;right;convert e using 2 <;>push_cast <;>ring
theorem polynomials {n:ℕ}(hn:0<n)(P Q:ℂ[X])
    (eq:∀v,JH (H n) (fun u=>P.eval u-Q.eval u) (fun _=>0) v=0):P=Q:=by
  have hi:Function.Injective (fun k:ℕ=>H n+1+(k:ℂ)):=by intro i j e;exact_mod_cast add_left_cancel e
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  exact sub_eq_zero.mp (grid hn _ eq k)
#print axioms polynomials
end
end AdS4CFT3.MellinEvenKKWardKernel
