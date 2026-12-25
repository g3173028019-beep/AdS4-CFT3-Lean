import AdS4CFT3.HarmonicFischer
/-! Top harmonic projection of any homogeneous angular product, with
only its test state harmonic. Lower polynomial terms are shown to be
orthogonal by the actual angular trace recurrence; no projection or
angular vertex is inserted as an assumption. -/
noncomputable section
namespace AdS4CFT3.OneSidedFischer
open ABJM MvPolynomial HarmonicFischer
open scoped ComplexConjugate
abbrev P:=MixedPolynomial

theorem trace_hom {n:ℕ} {p:P} (h:p.IsHomogeneous n):(mixedTrace p).IsHomogeneous (n-2):=by
  rw [mixedTrace_apply]
  apply IsHomogeneous.sum
  intro i _;exact h.pderiv.pderiv

theorem deriv_const {p:P} (h:p.IsHomogeneous 0) (i:MixedIndex):pderiv i p=0:=by
  have e:p=C (p.coeff 0):=totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous MixedIndex).mpr h)
  rw [e,pderiv_C]

theorem trace_low {n:ℕ} {p:P} (h:p.IsHomogeneous n) (hn:n<2):mixedTrace p=0:=by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro i _
  apply deriv_const;have hd:=h.pderiv (i:=Sum.inr i)
  rwa [show n-1=0 by omega] at hd

theorem zero_left (q:P):gram 0 q=0:=by simp [gram]

theorem recur {m n r:ℕ} {p q:P} (h:p.IsHomogeneous m) (g:q.IsHomogeneous n)
    (hg:mixedTrace q=0) (hd:m+n=r+r):
    ((r:ℂ)*(r+3))*gram p q=gram (mixedTrace p) q+∑ i:MixedIndex,gram (pderiv i p) (pderiv i q):=by
  have z:(p*HarmonicAdjoint.sharp q).IsHomogeneous (r+r):=hd ▸ h.mul (HarmonicAdjoint.homogeneous g)
  rw [gram,←AngularPizzetti.trace_homogeneous z,HarmonicAdjoint.product,hg,map_zero,mul_zero,add_zero,map_add,map_sum]
  rfl

/-- Any lower homogeneous test polynomial of matching parity is
orthogonal to the larger-degree harmonic. -/
theorem below (m t:ℕ) (p q:P) (h:p.IsHomogeneous m) (g:q.IsHomogeneous (m+2*(t+1))) (hg:mixedTrace q=0):gram p q=0:=by
  induction m using Nat.strong_induction_on generalizing t p q with
  | ind m ih=>
    have z:gram (mixedTrace p) q=0:=by
      rcases lt_or_ge m 2 with lo|hi
      · rw [trace_low h lo,zero_left]
      · apply ih (m-2) (by omega) (t+1) _ _ (trace_hom h) _ hg
        convert g using 1 <;> omega
    have w (i:MixedIndex):gram (pderiv i p) (pderiv i q)=0:=by
      rcases Nat.eq_zero_or_pos m with hz|hm
      · subst m;rw [deriv_const h,zero_left]
      · apply ih (m-1) (by omega) t _ _ h.pderiv _ (by rw [HarmonicAdjoint.trace_deriv,hg,map_zero])
        have e:((m+2*(t+1))-1)=(m-1)+2*(t+1):=by omega
        exact e ▸ g.pderiv
    have c:=recur (r:=m+t+1) h g hg (by omega)
    rw [z,zero_add,Finset.sum_eq_zero (fun i _=>w i)] at c
    apply (mul_eq_zero.mp c).resolve_left;apply mul_ne_zero
    · exact_mod_cast (by omega:m+t+1≠0)
    · exact_mod_cast (by omega:m+t+1+3≠0)

/-- One-sided Fischer identity: the first polynomial need not satisfy
any field equation or trace condition. -/
theorem top (n:ℕ) (p q:P) (h:p.IsHomogeneous n) (g:q.IsHomogeneous n) (hg:mixedTrace q=0):
    ((n+3).factorial:ℂ)*gram p q=6*form q p:=by
  induction n generalizing p q with
  | zero=> exact spherical 0 p q h g (trace_low h (by decide)) hg
  | succ n ih=>
    have z:gram (mixedTrace p) q=0:=by
      cases n with
      | zero=>rw [trace_low h (by decide),zero_left]
      | succ j=>exact below j 0 _ _ (trace_hom h) (by simpa [Nat.add_assoc] using g) hg
    have hi (i:MixedIndex):((n+3).factorial:ℂ)*gram (pderiv i p) (pderiv i q)=6*form (pderiv i q) (pderiv i p):=
      ih _ _ h.pderiv g.pderiv (by rw [HarmonicAdjoint.trace_deriv,hg,map_zero])
    have e:=Finset.sum_congr rfl (fun i (_:i∈(Finset.univ:Finset MixedIndex))=>hi i)
    have recu:=recur h g hg (r:=n+1) rfl;rw [z,zero_add] at recu
    rw [←Finset.mul_sum,←Finset.mul_sum,←recu,derivative_sum h q] at e
    have he:((n+1+3).factorial:ℂ)=((n+1:ℂ)+3)*((n+3).factorial:ℂ):=by
      rw [show n+1+3=n+3+1 by omega,Nat.factorial_succ];push_cast;ring
    rw [he];apply mul_left_cancel₀ (show (n:ℂ)+1≠0 by exact_mod_cast (Nat.succ_ne_zero n))
    push_cast at e;linear_combination e

end AdS4CFT3.OneSidedFischer
#print axioms AdS4CFT3.OneSidedFischer.top

