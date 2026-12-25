import AdS4CFT3.SingletonHarmonicQuotient
import AdS4CFT3.HarmonicNorm
/-! Exact normalized round-lens norm of the image of the actually
unit-normalized highest scalar oscillator ket. -/
noncomputable section
namespace AdS4CFT3.SingletonHighestNorm
open SingletonKets SingletonTensorStates SingletonScalarSymbol SingletonHarmonicQuotient
open ABJM MvPolynomial HarmonicNorm Gravity MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def xvar (b:Bool):MixedPolynomial:=if b then X (.inr 3) else X (.inl 0)

theorem vacuum (b:Bool) : singleSymbol b (0,0,component b)=xvar b := by
  have eh : scalarKet false 0 0 0=ket (0,0,component false):=by
    change (1:ℂ) • ket _ = ket _;rw [one_smul];rfl
  have ea : scalarKet true 0 0 3=ket (0,0,component true):=by
    change (1:ℂ) • ket _ = ket _;rw [one_smul];rfl
  cases b
  · have e:=letter_on false false 0 0 0;rw [eh] at e; simpa [letter,xvar,slot] using e
  · have e:=letter_on true true 0 0 3;rw [ea] at e; simpa [letter,xvar,slot] using e

theorem word_image (w:List Bool) : wordSymbol w (idx w)=(w.map xvar).prod := by
  induction w with
  | nil => rfl
  | cons b w ih => change singleSymbol b (0,0,component b)*wordSymbol w (idx w)=_;rw [vacuum,ih];rfl

theorem highest_image (p q:ℕ) :
    symbol (word p q) (ket (idx (word p q)))=ProtectedHarmonic.primary p q := by
  rw [symbol,fromKet_apply,word_image]
  simp [word,List.map_append,List.map_replicate,xvar,ProtectedHarmonic.primary]

def highest (k p q:ℕ) [NeZero k] (h:(k:ℤ)∣((p:ℤ)-q)) : gaugeFixed k p q := by
  refine ⟨ket (idx (word p q)),?_,(gauge_iff k p q _).mpr (Or.inl h)⟩
  change SingletonPairTrace.freeTrace _ _=0
  rw [trace_formula,highest_image,ProtectedHarmonic.traceless]

theorem image_lens (k p q:ℕ) [NeZero k] (h:(k:ℤ)∣((p:ℤ)-q)) :
    toLens k p q (highest k p q h)=mixedLensRestriction k p q (ProtectedHarmonic.descended k p q h) := by
  apply congrArg (mixedLensRestriction k p q)
  exact Subtype.ext (Subtype.ext (Subtype.ext (highest_image p q)))

def row (i:Fin 4) (n:ℕ):Row:=fun j=>if j=i then n else 0

theorem row_weight (i:Fin 4) (n:ℕ) : HarmonicNorm.weight (row i n)=n := by simp [HarmonicNorm.weight,row]
theorem row_mon (i:Fin 4) (n:ℕ) (x:Transverse) : mon (row i n) x=(x i)^n := by
  rw [mon,Finset.prod_eq_single i]
  · simp [row]
  · intro j _ h;simp [row,h]
  · simp

theorem norm_constant (p q:ℕ) : moment (row 0 p+row 3 q)=6*p.factorial*q.factorial/(p+q+3).factorial := by
  rw [moment,weight_add,row_weight,row_weight]
  have f : multiFact (row 0 p+row 3 q)=(p.factorial:ℝ)*q.factorial:=by
    simp only [multiFact,Fin.prod_univ_four,Pi.add_apply,row]
    norm_num
  rw [f];ring

theorem normalization (k p q:ℕ) [NeZero k] (h:(k:ℤ)∣((p:ℤ)-q)) :
    inner ℂ (state p q) (state p q)=1 ∧
    (∫ x, toLens k p q (highest k p q h) x * conj (toLens k p q (highest k p q h) x)
      ∂lensProbability k) = (6*(p.factorial:ℂ)*q.factorial)/(p+q+3).factorial := by
  constructor
  · rw [state,KetUnitary.inner_image,pair_ket,if_pos rfl]
  · have ha:Allowed k (row 0 p) (row 3 q):=by simpa [Allowed,row_weight] using h
    have e : toLens k p q (highest k p q h)=mixedMon (row 0 p) (row 3 q) ha:=by
      rw [image_lens];funext x;induction x using Quotient.inductionOn with
      | _ s =>
        change mixedEval (fun j=>s.val j) (ProtectedHarmonic.primary p q)=overlap _ _ s
        simp [ProtectedHarmonic.eval_primary,overlap,row_mon]
    rw [e,mixed_gram,if_pos (add_comm _ _),norm_constant];push_cast;rfl

end AdS4CFT3.SingletonHighestNorm
#print axioms AdS4CFT3.SingletonHighestNorm.normalization

