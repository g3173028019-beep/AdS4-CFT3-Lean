import AdS4CFT3.M2CherednikNormalWords
/-! # Exact generator multiplication in finite-N PBW coordinates
These are identities in End(C[x_1,...,x_N]), not formal reorderings.
The c-dependent contact contains the transposition acting on the entire
remaining momentum word and permutation, and loses one momentum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D relabel delta exchange)
variable {N:ℕ}

theorem pos_one : posOp (1:State N)=1:=by
  apply LinearMap.ext;intro F;change 1*F=F;rw [one_mul]

theorem pos_product (f q:State N):posOp (f*q)=posOp f*posOp q:=by
  apply LinearMap.ext;intro F;change (f*q)*F=f*(q*F);rw [mul_assoc]

theorem perm_one : permOp (1:Group N)=1:=by
  apply LinearMap.ext;intro F;change MvPolynomial.rename id F=F;rw [MvPolynomial.rename_id];rfl

theorem perm_product (g h:Group N):permOp (g*h)=permOp g*permOp h:=by
  apply LinearMap.ext;intro F
  change MvPolynomial.rename (g*h:Group N) F=MvPolynomial.rename g (MvPolynomial.rename h F)
  rw [MvPolynomial.rename_rename];rfl

theorem move_past_position (g:Group N)(f:State N):
    permOp g*posOp f=posOp (relabel g f)*permOp g:=by
  apply LinearMap.ext;intro F;exact map_mul (relabel g) f F

theorem move_past_momentum (g:Group N)(c:ℂ)(l:List (Fin N)):
    permOp g*momenta c l=momenta c (l.map g)*permOp g:=by
  induction l with
  | nil=>simp [momenta]
  | cons i l ih=>
    have contact:permOp g*D c i=D c (g i)*permOp g:=by
      apply LinearMap.ext;intro F;exact M2DunklFinite.dunkl_covariant c g i F
    simp only [List.map_cons,momenta]
    rw [←mul_assoc,contact,mul_assoc,ih,←mul_assoc]

def transported (g:Group N)(b:Exponent N):Exponent N:=exponentOf ((colorList b).map g)
def prepend (i:Fin N)(b:Exponent N):Exponent N:=exponentOf (i::colorList b)

theorem transport_degree (g:Group N)(b:Exponent N):height (transported g b)=height b:=by
  unfold transported height
  exact (canonical_reorders _).length_eq.trans (List.length_map _)

theorem prepend_degree (i:Fin N)(b:Exponent N):height (prepend i b)=height b+1:=by
  exact (canonical_reorders _).length_eq

theorem transported_word (c:ℂ)(g:Group N)(b:Exponent N):
    momenta c (colorList (transported g b))=momenta c ((colorList b).map g):=
  reorder_colors c (canonical_reorders _)

theorem prepended_word (c:ℂ)(i:Fin N)(b:Exponent N):
    momenta c (colorList (prepend i b))=D c i*momenta c (colorList b):=
  reorder_colors c (canonical_reorders _)

theorem left_position_entry (c:ℂ)(u:Label N)(f q:State N):
    posOp f*normalTerm c u q=normalTerm c u (f*q):=by
  change posOp f*(posOp q*_*_)=posOp (f*q)*_*_
  rw [pos_product];simp only [mul_assoc]

theorem left_permutation_entry (c:ℂ)(g:Group N)(u:Label N)(q:State N):
    permOp g*normalTerm c u q=normalTerm c (g*u.1,transported g u.2) (relabel g q):=by
  change permOp g*(posOp q*momenta c (colorList u.2)*permOp u.1)=
    posOp (relabel g q)*momenta c (colorList (transported g u.2))*permOp (g*u.1)
  rw [←mul_assoc,←mul_assoc,move_past_position,mul_assoc _ (permOp g),move_past_momentum,
    transported_word,perm_product]
  simp only [mul_assoc]

theorem right_permutation_entry (c:ℂ)(u:Label N)(q:State N)(g:Group N):
    normalTerm c u q*permOp g=normalTerm c (u.1*g,u.2) q:=by
  change (posOp q*_*permOp u.1)*permOp g=posOp q*_*permOp (u.1*g)
  rw [perm_product,mul_assoc]

/-- Arbitrary coefficient commutator directly from the polynomial divided
differences; the diagonal j=i term is zero by the divided-operator convention. -/
theorem contact_wave (c:ℂ)(i:Fin N)(q F:State N):
    D c i (q*F)=q*D c i F+(pderiv i q)*F-
      C c*∑j:Fin N,delta i j q*exchange i j F:=by
  rw [M2DunklFinite.action_at,M2DunklFinite.action_at,pderiv_mul]
  simp only [M2DunklFinite.delta_twisted_product,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem contact_operator (c:ℂ)(i:Fin N)(q:State N):
    D c i*posOp q=posOp q*D c i+posOp (pderiv i q)-
      c • ∑j:Fin N,posOp (delta i j q)*permOp (Equiv.swap i j):=by
  apply LinearMap.ext;intro F
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    Module.End.mul_apply]
  change D c i (q*F)=q*D c i F+(pderiv i q)*F-c • ∑j:Fin N,delta i j q*exchange i j F
  rw [Algebra.smul_def];exact contact_wave c i q F

theorem left_momentum_entry (c:ℂ)(i:Fin N)(u:Label N)(q:State N):
    D c i*normalTerm c u q=normalTerm c (u.1,prepend i u.2) q+
      normalTerm c u (pderiv i q)-
      c • ∑j:Fin N,normalTerm c ((Equiv.swap i j)*u.1,transported (Equiv.swap i j) u.2) (delta i j q):=by
  let R:=momenta c (colorList u.2)*permOp u.1
  have correction (j:Fin N):
      posOp (delta i j q)*permOp (Equiv.swap i j)*R=
      normalTerm c ((Equiv.swap i j)*u.1,transported (Equiv.swap i j) u.2) (delta i j q):=by
    have hc:=move_past_momentum (Equiv.swap i j) c (colorList u.2)
    change _=posOp (delta i j q)*momenta c (colorList (transported (Equiv.swap i j) u.2))*
      permOp ((Equiv.swap i j)*u.1)
    rw [transported_word,perm_product]
    dsimp [R];simp only [mul_assoc];rw [←mul_assoc (permOp _) (momenta _ _),hc,mul_assoc]
  change D c i*(posOp q*momenta c (colorList u.2)*permOp u.1)=_
  rw [mul_assoc (posOp q),←mul_assoc]
  change (D c i*posOp q)*R=_
  rw [contact_operator,sub_mul,add_mul,smul_mul_assoc,Finset.sum_mul]
  simp only [correction]
  change (posOp q*D c i)*R+posOp (pderiv i q)*R-_=
    (posOp q*momenta c (colorList (prepend i u.2))*permOp u.1)+
    (posOp (pderiv i q)*momenta c (colorList u.2)*permOp u.1)-_
  rw [prepended_word];simp only [R,mul_assoc]

#print axioms left_momentum_entry
#print axioms left_permutation_entry
end AdS4CFT3.M2CherednikPBW
