import AdS4CFT3.CartanTurns
/-! A unitary highest-weight ray is preserved by its compact Cartan
(up to its scalar phase). The common-domain inner products of charge
images are then Cartan-invariant. Three explicit geometric quarter-turns
separate the entire real odd basis and eliminate all cross terms.
No off-diagonal orthogonality is postulated. -/
noncomputable section
namespace AdS4CFT3.RayCartanCovariance
open FlavorCartans SuperchargeBasis BPSSquares UnitaryBPS Orthosymplectic
open InternalKillingBracket CartanTurns

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- An ordinary unitary rotation implements the odd automorphism g;
on the chosen ray it is a common phase, commuting with odd operators.
The real-linear formulation also applies to realifications of complex
unitary representations; there the second isometry is multiplication
by the vector's unit-modulus character. -/
structure RayRotation (k:ℕ) (π:Core (Label k 0) V) (v:V)
    (g:Odd (Label k 0)→Odd (Label k 0)) where
  U : V≃ₗᵢ[ℝ]V
  phase : V≃ₗᵢ[ℝ]V
  intertwines : ∀ Q x,U (π.odd Q x)=π.odd (g Q) (U x)
  scalar_commutes : ∀ Q x,phase (π.odd Q x)=π.odd Q (phase x)
  preserves_ray : U v=phase v

structure Compact (k:ℕ) (π:Core (Label k 0) V) (v:V) where
  energy : RayRotation k π v (eTurn k)
  angular : RayRotation k π v (jTurn k)
  internal : ∀ a,RayRotation k π v (iTurn k a)

def B {k:ℕ} (π:Core (Label k 0) V) (v:V) (Q P:Odd (Label k 0)) : ℝ :=
  inner ℝ (π.odd Q v) (π.odd P v)

theorem invariance {k:ℕ} {π:Core (Label k 0) V} {v:V} {g} (S:RayRotation k π v g) (Q P) :
    B π v (g Q) (g P)=B π v Q P := by
  have eq (X): S.U (π.odd X v)=S.phase (π.odd (g X) v):=by
    rw [S.intertwines,S.preserves_ray,←S.scalar_commutes]
  calc _=inner ℝ (S.phase (π.odd (g Q) v)) (S.phase (π.odd (g P) v)) := (S.phase.inner_map_map _ _).symm
       _=inner ℝ (S.U (π.odd Q v)) (S.U (π.odd P v)) := by rw [eq,eq]
       _=_ := S.U.inner_map_map _ _

private theorem B_smul {k : ℕ} (π:Core (Label k 0) V) (v:V) (c d:ℝ) (Q P) :
    B π v (c • Q) (d • P)=c*d*B π v Q P := by simp [B,real_inner_smul_left,real_inner_smul_right];ring
theorem B_comm {k:ℕ} (π:Core (Label k 0) V) (v:V) (Q P) : B π v Q P=B π v P Q := real_inner_comm _ _

private theorem axes {k:ℕ} {π:Core (Label k 0) V} {v:V} (C:Compact k π v) (a c:A) (ha:a≠c)
    (b s r f t l:Bool) : B π v (member k (a,b,s,r)) (member k (c,f,t,l))=0 := by
  let X:=member k (a,b,s,r);let Y:=member k (c,f,t,l)
  have e:=(invariance (C.internal a) (iTurn k a X) (iTurn k a Y)).trans (invariance (C.internal a) X Y)
  dsimp only [X,Y] at e;rw [i_half,i_half,if_pos rfl,if_neg (Ne.symm ha),B_smul] at e;linarith

private theorem spins {k:ℕ} {π:Core (Label k 0) V} {v:V} (C:Compact k π v) (a:A)
    (b s r f t l:Bool) (h:b≠f) : B π v (member k (a,b,s,r)) (member k (a,f,t,l))=0 := by
  let X:=member k (a,b,s,r);let Y:=member k (a,f,t,l)
  have e:=(invariance C.energy (jTurn k X) (jTurn k Y)).trans (invariance C.angular X Y)
  dsimp only [X,Y] at e;rw [ej_sign,ej_sign,B_smul] at e
  cases b <;> cases f <;> simp_all [sig,signZ] <;> linarith

private theorem signs {k:ℕ} {π:Core (Label k 0) V} {v:V} (C:Compact k π v) (a:A)
    (b s r t l:Bool) (h:s≠t) : B π v (member k (a,b,s,r)) (member k (a,b,t,l))=0 := by
  let X:=member k (a,b,s,r);let Y:=member k (a,b,t,l)
  have e:=(invariance C.energy (iTurn k a X) (iTurn k a Y)).trans (invariance (C.internal a) X Y)
  dsimp only [X,Y] at e;rw [ei_sign,ei_sign,B_smul] at e
  cases s <;> cases t <;> simp_all [sig,signZ] <;> linarith

private theorem phases {k:ℕ} {π:Core (Label k 0) V} {v:V} (C:Compact k π v) (a:A)
    (b s:Bool) : B π v (member k (a,b,s,false)) (member k (a,b,s,true))=0 := by
  have e:=invariance (C.internal a) (member k (a,b,s,false)) (member k (a,b,s,true))
  simp only [i_member,if_pos rfl,Bool.not_false,Bool.not_true,B_smul,sig,signZ,Bool.false_eq_true,if_true,if_false,Int.cast_neg,
    Int.cast_one] at e
  rw [B_comm π v (member k (a,b,s,true))] at e;linarith

theorem orthogonal_images {k:ℕ} {π:Core (Label k 0) V} {v:V} (C:Compact k π v)
    (i j:Idx) (h:i≠j) : B π v (member k i) (member k j)=0 := by
  rcases i with ⟨a,b,s,r⟩;rcases j with ⟨c,f,t,l⟩
  by_cases ha:a=c
  · subst c;by_cases hb:b=f
    · subst f;by_cases hs:s=t
      · subst t;cases r <;> cases l
        · exact (h rfl).elim
        · exact phases C a b s
        · rw [B_comm];exact phases C a b s
        · exact (h rfl).elim
      · exact signs C a b s r t l hs
    · exact spins C a b s r f t l hb
  · exact axes C a c ha b s r f t l

end AdS4CFT3.RayCartanCovariance
#print axioms AdS4CFT3.RayCartanCovariance.orthogonal_images
