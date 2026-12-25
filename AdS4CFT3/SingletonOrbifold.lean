import AdS4CFT3.SingletonTensorStates
/-! Rank-one gauge projection of the actual free tensor state and the
matching one-particle lens harmonic. The matched objects here are the
two specified highest-weight lines, not the full interacting sectors. -/
noncomputable section
namespace AdS4CFT3.SingletonOrbifold
open SingletonTensorStates ProtectedHarmonic ABJM
open scoped ComplexConjugate
def letter (g:Circle) (b:Bool) : ℂ := if b then conj (g:ℂ) else g
def multiplier (g:Circle) (w:List Bool) : ℂ := (w.map (letter g)).prod
theorem character (g:Circle) (p q:ℕ) : multiplier g (word p q)=(g:ℂ)^((p:ℤ)-q) := by
  simp only [multiplier,word,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,letter,
    Bool.false_eq_true,if_true,if_false,←Circle.coe_inv_eq_conj,Circle.coe_inv]
  rw [zpow_sub₀ (Circle.coe_ne_zero g)];simp [div_eq_mul_inv,inv_pow]

def action (g:Circle) (p q:ℕ) (x:KetUnitary.Space (Labels (word p q))) := multiplier g (word p q) • x

theorem fixed_iff (k p q:ℕ) [NeZero k] :
    (∀ g:residual k,action g.val p q (state p q)=state p q) ↔ (k:ℤ)∣((p:ℤ)-q) := by
  rw [←residual_int_character_iff];constructor
  · intro hh g;have e:=hh g
    change multiplier _ _ • state p q=state p q at e;rw [character] at e
    have z:(((g.val:ℂ)^((p:ℤ)-q))-1) • state p q=0:=by rw [sub_smul,e,one_smul,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right (state_nonzero p q))
  · intro hh g;unfold action;rw [character,hh,one_smul]

theorem same_projection (k p q:ℕ) [NeZero k] :
    (∀ g:residual k,action g.val p q (state p q)=state p q) ↔ harmonic p q∈invariantBiforms k p q :=
  (fixed_iff k p q).trans (invariant_iff k p q).symm

def boundary (p q:ℕ) := LinearEquiv.toSpanNonzeroSingleton ℂ _ (state p q) (state_nonzero p q)
def bulk (k p q:ℕ) [NeZero k] (hk:(k:ℤ)∣((p:ℤ)-q)) :=
  LinearEquiv.toSpanNonzeroSingleton ℂ _ (mixedLensRestriction k p q (descended k p q hk)) (nonzero_on_lens k p q hk)

/-- Normalize the comparison by sending the specified normalized
constituent ket to the explicit polynomial function. No full Hilbert
isometry or dynamical operator equality is claimed by this map. -/
def highestLine (k p q:ℕ) [NeZero k] (hk:(k:ℤ)∣((p:ℤ)-q)) :=
  (boundary p q).symm.trans (bulk k p q hk)
theorem intertwines (k p q:ℕ) [NeZero k] (hk:(k:ℤ)∣((p:ℤ)-q)) (c:ℂ) :
    highestLine k p q hk (boundary p q c)=bulk k p q hk c := by simp [highestLine]

end AdS4CFT3.SingletonOrbifold
#print axioms AdS4CFT3.SingletonOrbifold.same_projection
