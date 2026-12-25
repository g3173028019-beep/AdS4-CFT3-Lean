import AdS4CFT3.M2DunklFiniteContacts
/-! # Weyl covariance and actual finite values at coincident branes
Conjugating the polynomial divided-difference operators permutes their
two color labels. At an eigenvalue collision the quotient has an
explicit derivative value, obtained by differentiating its previously
proved polynomial identity, with no numerical limiting prescription. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open MvPolynomial Finset
variable {N:ℕ}
def relabel (g:Equiv.Perm (Fin N)):Wave N→ₐ[ℂ]Wave N:=MvPolynomial.rename g

theorem swap_under_rename (g:Equiv.Perm (Fin N))(i j:Fin N)(P:Wave N):
    relabel g (exchange i j P)=exchange (g i) (g j) (relabel g P):=by
  simp only [relabel,exchange,MvPolynomial.rename_rename]
  have e:(g:Fin N→Fin N) ∘ (Equiv.swap i j:Fin N→Fin N)=
      (Equiv.swap (g i) (g j):Fin N→Fin N) ∘ g:=by
    funext k
    have a:=Equiv.congr_fun (Equiv.symm_trans_swap_trans i j g) (g k)
    change g ((Equiv.swap i j) (g.symm (g k)))=(Equiv.swap (g i) (g j)) (g k) at a
    rw [g.symm_apply_apply] at a;exact a
  rw [e]

theorem separation_relabels (g:Equiv.Perm (Fin N))(i j:Fin N):
    relabel g (separation i j)=separation (g i) (g j):=by simp [relabel,separation]

theorem delta_covariant (g:Equiv.Perm (Fin N))(i j:Fin N)(P:Wave N):
    relabel g (delta i j P)=delta (g i) (g j) (relabel g P):=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · apply mul_left_cancel₀ (separation_ne (g.injective.ne e))
    change separation (g i) (g j)*relabel g (divided i j P)=separation (g i) (g j)*divided (g i) (g j) (relabel g P)
    rw [←separation_relabels g i j,←map_mul,divisible_identity,map_sub,swap_under_rename,
      separation_relabels,divisible_identity]

theorem dunkl_covariant (c:ℂ)(g:Equiv.Perm (Fin N))(i:Fin N)(P:Wave N):
    relabel g (D c i P)=D c (g i) (relabel g P):=by
  rw [action_at,action_at,map_sub,map_mul,map_sum,show relabel g (C c)=C c from (relabel g).commutes _]
  have e:relabel g (pderiv i P)=pderiv (g i) (relabel g P):=(MvPolynomial.pderiv_rename g.injective i P).symm
  rw [e];simp only [delta_covariant]
  exact congrArg (fun t=>pderiv (g i) (relabel g P)-C c*t) (Equiv.sum_comp g (fun j=>delta (g i) j (relabel g P)))

theorem swap_D (c:ℂ)(a b i:Fin N)(P:Wave N):
    exchange a b (D c i P)=D c (Equiv.swap a b i) (exchange a b P):=
  dunkl_covariant c (Equiv.swap a b) i P

theorem radial_relabels (c:ℂ)(g:Equiv.Perm (Fin N))(P:Wave N):
    relabel g (radialLaplacian c P)=radialLaplacian c (relabel g P):=by
  rw [radialLaplacian,map_sum,radialLaplacian]
  simp only [dunkl_covariant];exact Equiv.sum_comp g (fun i=>D c i (D c i (relabel g P)))

theorem radial_is_physical (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):(radialLaplacian c P).IsSymmetric:=by
  intro g;change relabel g (radialLaplacian c P)=_
  rw [radial_relabels,show relabel g P=P from inv g]

theorem exchange_at_wall (u:Fin N→ℂ)(i j:Fin N)(coll:u i=u j)(P:Wave N):
    MvPolynomial.eval u (exchange i j P)=MvPolynomial.eval u P:=by
  rw [exchange,MvPolynomial.eval_rename]
  have fixed:u ∘ (Equiv.swap i j:Fin N→Fin N)=u:=by
    funext s;exact Equiv.apply_swap_eq_self coll s
  rw [fixed]

theorem divided_at_collision (u:Fin N→ℂ)(i j:Fin N)(coll:u i=u j)(P:Wave N):
    MvPolynomial.eval u (delta i j P)=MvPolynomial.eval u (pderiv i P)-MvPolynomial.eval u (pderiv j P):=by
  by_cases e:i=j
  · subst j;simp [delta,divided]
  · have id:=congrArg (fun Q:Wave N=>MvPolynomial.eval u (pderiv i Q)) (divisible_identity i j P)
    have grad:pderiv i (separation i j)=1:=by simp [separation,pderiv_X,Pi.single_apply,e,Ne.symm e]
    have zero:MvPolynomial.eval u (separation i j)=0:=by simp [separation,coll]
    have swapGrad:pderiv i (exchange i j P)=exchange i j (pderiv j P):=by
      have hi:=MvPolynomial.pderiv_rename (Equiv.swap i j).injective j P
      rw [Equiv.swap_apply_right] at hi;exact hi
    simp only [pderiv_mul,map_sub,map_add,map_mul,grad,zero,zero_mul,map_one,mul_one,zero_add,
      swapGrad,exchange_at_wall u i j coll] at id
    change MvPolynomial.eval u (divided i j P)=_
    simpa only [one_mul,add_zero] using id

/-- The radial contact at a collision is a difference of Hessian
entries, not a pole or an independent boundary datum. -/
theorem radial_pair_wall_value (u:Fin N→ℂ)(i j:Fin N)(coll:u i=u j)(P:Wave N):
    MvPolynomial.eval u (delta i j (pderiv i P))=
      MvPolynomial.eval u (pderiv i (pderiv i P))-MvPolynomial.eval u (pderiv j (pderiv i P)):=
  divided_at_collision u i j coll (pderiv i P)

#print axioms dunkl_covariant
#print axioms radial_pair_wall_value
end AdS4CFT3.M2DunklFinite

