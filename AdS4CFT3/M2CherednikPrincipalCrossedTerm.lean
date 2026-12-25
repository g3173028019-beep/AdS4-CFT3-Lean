import AdS4CFT3.M2CherednikOrderFiltration
/-! # Principal product and lower-order defects in the true polynomial image
The order-zero group acts on both the coefficient and the momentum
exponents. Keeping that action is essential: in the labelled algebra
the principal product is a crossed product, not a commutative product. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D relabel delta)
variable {N:ℕ}

theorem zero_momentum_word:colorList (0:Exponent N)=[]:=by simp [colorList]

theorem zeroth_entry (c:ℂ)(g:Group N)(f:State N):
    normalTerm c (g,0) f=posOp f*permOp g:=by
  change posOp f*momenta c (colorList (0:Exponent N))*permOp g=_
  rw [zero_momentum_word,momenta,mul_one]

theorem identity_order_zero (c:ℂ):(1:Op N)∈ofOrder N c 0:=by
  have h:=entry_bound c ((1:Group N),(0:Exponent N)) (1:State N)
    (show height (0:Exponent N)≤0 by simp [height,zero_momentum_word])
  simpa only [zeroth_entry,pos_one,perm_one,one_mul] using h

theorem word_filtered (c:ℂ)(l:List (Fin N)):momenta c l∈ofOrder N c l.length:=by
  simpa only [mul_one,add_zero] using mul_word_bound c l 0 (identity_order_zero c)

theorem right_group_filtered (c:ℂ)(g:Group N)(d:ℕ){A:Op N}(ha:A∈ofOrder N c d):
    A*permOp g∈ofOrder N c d:=by
  have h:=mul_permutation_bound c g 0 (identity_order_zero (N:=N) c)
  rw [mul_one] at h
  simpa only [add_zero] using actual_filtered_product c d 0 ha h

theorem one_contact_degree (c:ℂ)(i:Fin N)(q:State N):
    D c i*posOp q-posOp q*D c i∈ofOrder N c 0:=by
  rw [contact_operator]
  have id:(posOp q*D c i+posOp (pderiv i q)-c • ∑j:Fin N,posOp (delta i j q)*permOp (Equiv.swap i j))-
      posOp q*D c i=posOp (pderiv i q)-c • ∑j:Fin N,posOp (delta i j q)*permOp (Equiv.swap i j):=by abel
  rw [id];apply (ofOrder N c 0).sub_mem
  · simpa only [mul_one] using mul_position_bound c (pderiv i q) 0 (identity_order_zero c)
  · apply (ofOrder N c 0).smul_mem;apply (ofOrder N c 0).sum_mem;intro j _
    have h:=entry_bound c ((Equiv.swap i j),(0:Exponent N)) (delta i j q)
      (show height (0:Exponent N)≤0 by simp [height,zero_momentum_word])
    rwa [zeroth_entry] at h

/-- A commutator with a position polynomial reduces the order of an actual
nonempty momentum string by at least one. -/
theorem word_contact_degree (c:ℂ)(i:Fin N)(l:List (Fin N))(q:State N):
    momenta c (i::l)*posOp q-posOp q*momenta c (i::l)∈ofOrder N c l.length:=by
  induction l generalizing i with
  | nil=>simpa only [momenta,mul_one,List.length_nil] using one_contact_degree c i q
  | cons j t ih=>
    let M:=momenta c (j::t)
    have inside:M*posOp q-posOp q*M∈ofOrder N c t.length:=ih j
    have a:=mul_momentum_bound c i t.length inside
    have b:=actual_filtered_product c 0 (j::t).length (one_contact_degree c i q)
      (word_filtered c (j::t))
    have b':(D c i*posOp q-posOp q*D c i)*M∈ofOrder N c (t.length+1):=by
      simpa only [zero_add,List.length_cons] using b
    change (D c i*M)*posOp q-posOp q*(D c i*M)∈ofOrder N c (t.length+1)
    have e:(D c i*M)*posOp q-posOp q*(D c i*M)=
        D c i*(M*posOp q-posOp q*M)+(D c i*posOp q-posOp q*D c i)*M:=by simp only [mul_sub,sub_mul,mul_assoc];abel
    rw [e];exact (ofOrder N c _).add_mem a b'

def crossedLabel (u v:Label N):Label N:=(u.1*v.1,u.2+transported u.1 v.2)
def crossedDefect (c:ℂ)(u v:Label N)(f q:State N):Op N:=
  posOp f*(momenta c (colorList u.2)*posOp (relabel u.1 q)-
    posOp (relabel u.1 q)*momenta c (colorList u.2))*
  momenta c (colorList (transported u.1 v.2))*permOp (u.1*v.1)

theorem actual_crossed_product (c:ℂ)(u v:Label N)(f q:State N):
    normalTerm c u f*normalTerm c v q=
    normalTerm c (crossedLabel u v) (f*relabel u.1 q)+crossedDefect c u v f q:=by
  change (posOp f*momenta c (colorList u.2)*permOp u.1)*normalTerm c v q=_
  rw [mul_assoc,left_permutation_entry]
  change (posOp f*momenta c (colorList u.2))*
      (posOp (relabel u.1 q)*momenta c (colorList (transported u.1 v.2))*permOp (u.1*v.1))=
    posOp (f*relabel u.1 q)*momenta c (colorList (u.2+transported u.1 v.2))*permOp (u.1*v.1)+_
  rw [pos_product,←full_momentum_product,crossedDefect];simp only [mul_sub,sub_mul,mul_assoc];abel

theorem crossed_defect_pure_position (c:ℂ)(u v:Label N)(f q:State N)(empty:height u.2=0):
    crossedDefect c u v f q=0:=by
  have no:colorList u.2=[]:=List.length_eq_zero_iff.mp empty
  simp [crossedDefect,no,momenta]

theorem crossed_defect_loses_order (c:ℂ)(u v:Label N)(f q:State N){k:ℕ}
    (order:height u.2=k+1):crossedDefect c u v f q∈ofOrder N c (k+height v.2):=by
  cases e:colorList u.2 with
  | nil=>simp [height,e] at order
  | cons i t=>
      have len:t.length=k:=by simpa [height,e] using order
      have con:=word_contact_degree c i t (relabel u.1 q)
      rw [←e,len] at con
      have first:=mul_position_bound c f k con
      have d:height (transported u.1 v.2)=height v.2:=transport_degree _ _
      have last:momenta c (colorList (transported u.1 v.2))∈ofOrder N c (height v.2):=by
        rw [←d];exact word_filtered c _
      exact right_group_filtered c _ _ (actual_filtered_product c _ _ first last)

#print axioms actual_crossed_product
#print axioms crossed_defect_loses_order
end AdS4CFT3.M2CherednikPBW
