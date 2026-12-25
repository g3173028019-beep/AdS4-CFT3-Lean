import AdS4CFT3.ThermalHairPolarDynamicCanonicalForm

/-!
# Exact inverse from the four canonical physical phase coordinates

The transformed symplectic form fixes Π_X,Π_W as linear functions
of C and P with a nonzero determinant. This gives a concrete inverse
at each exterior radius, so arbitrary canonical coordinates specify
precisely one constrained original cell. The chart never loses
the scalar normal or either independent metric integration constant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

abbrev PhaseCell:=Fin 4→ℂ
def phasePack (X W P Q : ℂ):PhaseCell:=![X,W,P,Q]

def determinant (r d s Z p b γ lam : ℂ):ℂ:=
  formA r d s Z p b γ lam*formK r d s Z p γ lam+
    formC r d s Z p γ lam*formD r d s Z p b γ lam

def encode (r d s Z p b γ lam z : ℂ) (u : Quad):PhaseCell:=
  phasePack u.grav u.scalar (gravMomentum r d s Z p b γ lam z u)
    (scalarMomentum r d s Z p b γ lam u)

def decode (r d s Z p b γ lam z : ℂ) (v : PhaseCell):Quad:=
  let u:=v 2-formB r d s Z p b γ lam z*v 1
  let A:=formA r d s Z p b γ lam
  let C:=formC r d s Z p γ lam
  let D:=formD r d s Z p b γ lam
  let K:=formK r d s Z p γ lam
  let Δ:=determinant r d s Z p b γ lam
  ⟨v 0,v 1,(K*u-C*v 3)/Δ,(D*u+A*v 3)/Δ⟩

theorem determinant_nonzero {r d s Z p b γ lam : ℂ} (dn : d≠0) (gn : γ≠0)
    (ln : lam≠0) (l2 : lam+2≠0) (tn : total r d s Z p γ lam≠0):
    determinant r d s Z p b γ lam≠0:=by
  unfold determinant
  rw [momentum_det_exact r d s Z p b γ lam tn]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (pow_ne_zero 2 dn)) gn) ln) l2) tn

theorem algebra_decode (A B C D K X W U N : ℂ) (H : A*K+C*D≠0):
    (K*((A*U+B*W+C*N)-B*W)-C*(K*N-D*U))/(A*K+C*D)=U ∧
    (D*((A*U+B*W+C*N)-B*W)+A*(K*N-D*U))/(A*K+C*D)=N:=by
  constructor <;> apply (div_eq_iff H).mpr <;> ring

theorem algebra_encode (A B C D K W U N : ℂ) (H : A*K+C*D≠0):
    A*((K*(U-B*W)-C*N)/(A*K+C*D))+B*W+C*((D*(U-B*W)+A*N)/(A*K+C*D))=U ∧
    K*((D*(U-B*W)+A*N)/(A*K+C*D))-D*((K*(U-B*W)-C*N)/(A*K+C*D))=N:=by
  constructor
  · calc _=(A*(K*(U-B*W)-C*N)+B*W*(A*K+C*D)+C*(D*(U-B*W)+A*N))/(A*K+C*D):=by field_simp [H]
         _=U:=(div_eq_iff H).mpr (by ring)
  · calc _=(K*(D*(U-B*W)+A*N)-D*(K*(U-B*W)-C*N))/(A*K+C*D):=by ring
         _=N:=(div_eq_iff H).mpr (by ring)

theorem decode_encode (r d s Z p b γ lam z : ℂ) (dn : determinant r d s Z p b γ lam≠0)
    (u : Quad):decode r d s Z p b γ lam z (encode r d s Z p b γ lam z u)=u:=by
  obtain ⟨X,W,U,N⟩:=u
  obtain ⟨e,f⟩:=algebra_decode (formA r d s Z p b γ lam) (formB r d s Z p b γ lam z)
    (formC r d s Z p γ lam) (formD r d s Z p b γ lam) (formK r d s Z p γ lam) X W U N dn
  unfold decode encode phasePack
  dsimp only [gravMomentum,scalarMomentum,determinant,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rw [e,f]

theorem encode_decode (r d s Z p b γ lam z : ℂ) (dn : determinant r d s Z p b γ lam≠0)
    (v : PhaseCell):encode r d s Z p b γ lam z (decode r d s Z p b γ lam z v)=v:=by
  obtain ⟨e,f⟩:=algebra_encode (formA r d s Z p b γ lam) (formB r d s Z p b γ lam z)
    (formC r d s Z p γ lam) (formD r d s Z p b γ lam) (formK r d s Z p γ lam) (v 1) (v 2) (v 3) dn
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact e
  · exact f

def encodeCell (r d s Z p b γ lam z : ℂ) (w : Cell):PhaseCell:=
  encode r d s Z p b γ lam z (read r s p z w)
def decodeCell (r d s Z p b γ lam z : ℂ) (v : PhaseCell):Cell:=
  restore r d s Z p b γ lam z (decode r d s Z p b γ lam z v)

theorem encoded_physical_inverse {r d s Z p b γ lam z : ℂ}
    (rn : r≠0) (sn : s≠0) (zn : z≠0) (tn : total r d s Z p γ lam≠0)
    (dn : determinant r d s Z p b γ lam≠0) {w : Cell}
    (H : diagonal r d s Z p b γ lam z w=0):
    decodeCell r d s Z p b γ lam z (encodeCell r d s Z p b γ lam z w)=w:=by
  unfold decodeCell encodeCell
  rw [decode_encode _ _ _ _ _ _ _ _ _ dn]
  exact restore_read rn sn zn d Z p b γ lam tn w H

theorem decoded_constrained {r d s Z p b γ lam z : ℂ}
    (rn : r≠0) (sn : s≠0) (zn : z≠0) (tn : total r d s Z p γ lam≠0)
    (v : PhaseCell):
    diagonal r d s Z p b γ lam z (decodeCell r d s Z p b γ lam z v)=0:=
  restored_diagonal rn sn zn d Z p b γ lam tn _

theorem encoded_decoded_cell {r d s Z p b γ lam z : ℂ}
    (sn : s≠0) (zn : z≠0) (dn : determinant r d s Z p b γ lam≠0) (v : PhaseCell):
    encodeCell r d s Z p b γ lam z (decodeCell r d s Z p b γ lam z v)=v:=by
  unfold encodeCell decodeCell
  rw [read_restore sn zn,encode_decode _ _ _ _ _ _ _ _ _ dn]

def standardForm (u v : PhaseCell):ℂ:=alt (u 0) (u 2) (v 0) (v 2)+alt (u 1) (u 3) (v 1) (v 3)

theorem canonical_form_encoded (r d s Z p b γ lam z : ℂ) (u v : Quad):
    standardForm (encode r d s Z p b γ lam z u) (encode r d s Z p b γ lam z v)=
      canonicalPair r d s Z p b γ lam z u v:=rfl

#print axioms decode_encode
#print axioms encode_decode
#print axioms encoded_physical_inverse
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
