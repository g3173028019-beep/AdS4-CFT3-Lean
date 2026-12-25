import AdS4CFT3.M2LocalContactInteracting
/-! # Exact OPE inside the actual finite-N massless mirror matrix integral
The average here is the archived normalized Fermi-gas minor, not a
chosen cyclic functional. The bounded Cartan word functions admit
the same finite partial-matching expansion pointwise, and hence in
the physical integral, including arbitrary ordered spectators on
both sides. The projected sector admits both center and relative
spectators. -/
noncomputable section
namespace AdS4CFT3.M2LocalContact
open M2MatrixWard M2FiniteCenter MesonPolarization
variable {N:ℕ}
theorem linear_sumL {A B ι:Type*}[AddCommMonoid A][AddCommMonoid B][Module ℝ A][Module ℝ B]
    (L:A→ₗ[ℝ]B)(s:List ι)(f:ι→A):
    L (sumL s f)=sumL s (fun i=>L (f i)):=by
  induction s with | nil=>simp | cons a l ih=>simp [ih]

def literalFields (u:List (Mark N)):List (Field N):=u.map toField
def relativeLetters (u:List (Mark N)):List (M2FiniteCenter.Letter N):=u.map (fun a=>Sum.inr (toField a))

theorem source_word (z:Config N)(u:List (Mark N)):
    wop z (literalFields u)=word (full z) u:=by simp only [literalFields,wop,word,List.map_map];rfl
theorem relative_word (z:Config N)(u:List (Mark N)):
    ((relativeLetters u).map (op z)).prod=word (interacting z) u:=by
  simp only [relativeLetters,List.map_map];rfl

theorem bounded_full_ope (pre post:List (Field N))(u v:List (Mark N)):
    wordBC (pre++(literalFields u++literalFields v)++post)=
    sumL (productTable contactWeight u v) (fun t=>
      t.coefficient • wordBC (pre++(literalFields t.right++literalFields t.left)++post)):=by
  apply bc_ext;intro z
  have swap:=congrArg (tested z pre post)
    (exact_word_product (full z) (full z) contactWeight (actual_full_cross z) u v)
  have join (a b:List (Mark N)):word (full z) a*word (full z) b=
      wop z (literalFields a++literalFields b):=by
    rw [←source_word,←source_word];simp [wop]
  rw [join,tested_word,linear_sumL] at swap
  simp only [value,map_smul,join,tested_word] at swap
  simpa only [linear_sumL,map_smul,ev_word] using swap

/-- No unproved positivity, assumed cancellation or approximation
under the integral. The actual microscopic observables include the
full oriented contraction after all possible internal propagators. -/
theorem observed_full_ope (pre post:List (Field N))(u v:List (Mark N)):
    observed (pre++(literalFields u++literalFields v)++post)=
    sumL (productTable contactWeight u v) (fun t=>
      t.coefficient*observed (pre++(literalFields t.right++literalFields t.left)++post)):=by
  simpa only [observed,linear_sumL,map_smul,smul_eq_mul] using congrArg avg (bounded_full_ope pre post u v)

def testedMixed (z:Config N)(pre post:List (M2FiniteCenter.Letter N)):Op N→ₗ[ℝ]ℝ:=
  vacuum.comp ((LinearMap.mulRight ℝ ((post.map (op z)).prod)).comp
    (LinearMap.mulLeft ℝ ((pre.map (op z)).prod)))

theorem tested_mixed_word (z:Config N)(pre post:List (M2FiniteCenter.Letter N))(u v:List (Mark N)):
    testedMixed z pre post (word (interacting z) u*word (interacting z) v)=
    ev z (mixedBC (pre++(relativeLetters u++relativeLetters v)++post)):=by
  rw [ev_mixed];change vacuum ((((pre.map (op z)).prod)*(word (interacting z) u*word (interacting z) v))*(post.map (op z)).prod)=vacuum _
  rw [←relative_word,←relative_word]
  simp only [List.map_append,List.prod_append,mul_assoc]

theorem bounded_interacting_ope [NeZero N] (pre post:List (M2FiniteCenter.Letter N))(u v:List (Mark N)):
    mixedBC (pre++(relativeLetters u++relativeLetters v)++post)=
    sumL (productTable projectedWeight u v) (fun t=>
      t.coefficient • mixedBC (pre++(relativeLetters t.right++relativeLetters t.left)++post)):=by
  apply bc_ext;intro z
  have swap:=congrArg (testedMixed z pre post)
    (exact_word_product (interacting z) (interacting z) projectedWeight (actual_interacting_cross z) u v)
  rw [linear_sumL] at swap
  simp only [value,map_smul,tested_mixed_word] at swap
  simpa only [linear_sumL,map_smul] using swap

theorem observed_interacting_ope [NeZero N] (pre post:List (M2FiniteCenter.Letter N))(u v:List (Mark N)):
    mixed (pre++(relativeLetters u++relativeLetters v)++post)=
    sumL (productTable projectedWeight u v) (fun t=>
      t.coefficient*mixed (pre++(relativeLetters t.right++relativeLetters t.left)++post)):=by
  simpa only [mixed,linear_sumL,map_smul,smul_eq_mul] using
    congrArg avg (bounded_interacting_ope pre post u v)

#print axioms observed_full_ope
#print axioms observed_interacting_ope
end AdS4CFT3.M2LocalContact

