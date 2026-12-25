import AdS4CFT3.D4FluxChargedQuadrupoleHarmonic
import Mathlib.Data.Fintype.CardEmbedding

/-! # Independent rank-one charged chiral cubic from Gaussian Wick pairings

For one M2 take the standard ABJM free-orbifold local operator dictionary:
the projected normal-ordered scalar polynomials inherit ordinary complex
free Wick contractions. No large-rank expansion, tree Witten vertex or
11d effective action enters. For Z_q=z₁^q and the same harmonic Y₄ used
in the bulk computation, evaluate the normal-ordered bilinear-pair table,
both positive external norms, and all oriented Wick pairings. A diagram
is encoded by two ordered choices of legs and a permutation of those
remaining (in increasing label order). Self-contractions at an insertion
are excluded. Any nonzero admitted q is divisible by k, but the local
coefficient depends only on q. Not an assertion about N>1. -/
noncomputable section
namespace AdS4CFT3.D4FluxSingleM2QuadrupoleWick
open Real Gravity ABJM
open scoped ComplexConjugate
abbrev I:=Fin 4
/-- Coefficient of :|z_i|² |z_j|²: counted once in the ordered basis. -/
def wt (i j:I):ℤ:=
  if j < i then 0 else if i=j then (if i=0 then 6 else 1) else if i=0 then -8 else 2
def extended (r:I→ℂ):ℂ:=∑i,∑j,(wt i j:ℂ)*r i*r j
theorem polynomial (r:I→ℂ):extended r=15*(r 0)^2-10*(∑i,r i)*r 0+(∑i,r i)^2 :=by
  norm_num [extended,wt,Fin.sum_univ_four] <;>ring
/-- This is exactly the chosen traceless KK polarization, not an
independent single-flavor flavor-density polynomial. -/
theorem same_mode (x:SevenSphere):extended (fun i=>x.val i*conj (x.val i))=
    mixedEval (fun i=>x.val i) D4FluxChargedQuadrupoleHarmonic.polynomial :=by
  rw [polynomial];simp only [D4FluxChargedQuadrupoleHarmonic.polynomial,D4FluxChargedQuadrupoleHarmonic.s,
    mixedEval,mixedRadius,MvPolynomial.smul_eq_C_mul,map_add,map_sub,map_mul,map_sum,MvPolynomial.eval_X,
    MvPolynomial.eval_C,Sum.elim_inl,Sum.elim_inr,Complex.star_def];ring
/-- Two permutations are possible when contracting two ordered legs.
The second node carries the conjugate species. -/
def pairing (i j u v:I):ℕ:=(if i=u ∧j=v then 1 else 0)+(if i=v ∧j=u then 1 else 0)
def hist (i j:I):ℕ:=if i=j then 2 else 1
theorem sorted_pair {i j u v:I} (h:i≤j) (l:u≤v):
    pairing i j u v=if i=u ∧j=v then hist i j else 0 :=by
  by_cases e:i=u ∧ j=v
  · rcases e with ⟨rfl,rfl⟩;by_cases a:i=j
    · subst j;simp [pairing,hist]
    · simp [pairing,hist,a]
  · have z:¬(i=v ∧j=u):=by rintro ⟨rfl,rfl⟩;exact e ⟨le_antisymm h l,(le_antisymm h l).symm⟩
    simp [pairing,e,z]
/-- One independent matching for each of the two orientations of a
complex propagator. Distinct sorted species pairs are orthogonal. -/
theorem local_gram (i j u v:I):
    (wt i j:ℝ)*wt u v*(pairing i j u v:ℝ)^2=
      if i=u ∧j=v then (wt i j:ℝ)^2*(hist i j:ℝ)^2 else 0 :=by
  by_cases a:i≤j <;>by_cases b:u≤v
  · rw [sorted_pair a b];by_cases e:i=u ∧j=v
    · rcases e with ⟨rfl,rfl⟩;simp [pow_two]
    · simp [e]
  · have h:wt u v=0:=by simp [wt,lt_of_not_ge b]
    have e:¬(i=u ∧j=v):=by rintro ⟨rfl,rfl⟩;exact b a
    simp [h,e]
  · have h:wt i j=0:=by simp [wt,lt_of_not_ge a]
    simp [h]
  · have h:wt i j=0:=by simp [wt,lt_of_not_ge a]
    simp [h]
def neutralNorm:ℝ:=∑i,∑j,∑u,∑v,(wt i j:ℝ)*wt u v*(pairing i j u v:ℝ)^2
theorem neutral_norm:neutralNorm=360 :=by
  unfold neutralNorm;simp_rw [local_gram]
  norm_num [Fin.sum_univ_four,wt,hist]
/-- Once the two excluded legs on each charged insertion are fixed,
the remaining q−2 legs are identified with Fin(q−2) in their order.
This finite type counts the oriented, label-sensitive Wick contractions. -/
abbrev Choices (q:ℕ):=(Fin 2 ↪ Fin q)×(Fin 2 ↪ Fin q)×Equiv.Perm (Fin (q-2))
def diagrams (q:ℕ):ℕ:=Fintype.card (Choices q)
theorem choices (q:ℕ) (Q:2≤q):diagrams q=q*(q-1)*q.factorial :=by
  obtain ⟨a,rfl⟩:∃a,q=a+2:=⟨q-2,by omega⟩
  simp [diagrams,Choices,Fintype.card_embedding_eq,Fintype.card_perm,Nat.descFactorial_succ,
    Nat.factorial_succ] <;>ring
def chargedNorm (q:ℕ):ℕ:=Fintype.card (Equiv.Perm (Fin q))
theorem charged_norm (q:ℕ):chargedNorm q=q.factorial:=by simp [chargedNorm,Fintype.card_perm]
/-- Only the pure first-flavor term at the neutral vertex can attach
to the polarizations Z_q, Z_q†. This is a flavor selection, not a
large-N planar truncation. -/
def coupling (q:ℕ):ℝ:=∑i,∑j,(wt i j:ℝ)*(if i=0 ∧ j=0 then (diagrams q:ℝ) else 0)
theorem select (q:ℕ):coupling q=6*diagrams q :=by simp [coupling,wt,Fin.sum_univ_four]
def unitOPE (q:ℕ):ℝ:=coupling q/((chargedNorm q:ℝ)*sqrt neutralNorm)
theorem squared (q:ℕ) (Q:2≤q):
    unitOPE q^2=(q:ℝ)^2*(q-1)^2/10 :=by
  have F:(q.factorial:ℝ)≠0:=by positivity
  rw [unitOPE,select,choices q Q,charged_norm,neutral_norm,div_pow,mul_pow,mul_pow,sq_sqrt (by norm_num)]
  push_cast [Nat.cast_sub (show 1≤q by omega)]
  field_simp [F] <;>ring
end AdS4CFT3.D4FluxSingleM2QuadrupoleWick
#print axioms AdS4CFT3.D4FluxSingleM2QuadrupoleWick.squared
