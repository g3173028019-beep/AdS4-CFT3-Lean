import AdS4CFT3.MellinOddKKSixthFiniteSource
/-!
# The actual seven-observable Ward system at radial order six

At each row of the four-leg expansion, only the highest angular term
of each lower radial level belongs to the sixth diagonal. All other
terms are in the already known fifth triangle. Separating the two gives
the seven measured Ward signals and the exact off-diagonal mixing
coefficients, with no arbitrary overlap matrix or supplied sixth
primary. The scalar row in particular is not a measurement of an
isolated scalar: every earlier sixth-shell spin is allowed to feed it.
The inverse applies directly to real-valued measurements.
-/
namespace AdS4CFT3.MellinOddKKSixthWardShell
open Finset
open MellinOddKKChargeReadout (source₀ block₀ head₀ spectrum)
open MellinOddKKSixthFiniteSource (Archive Expansion)
noncomputable section

def width (q i:ℕ):ℕ:=(6-q)+(q-i)
def background (p:ℚ) (g:ℕ→ℕ→ℝ) (q:ℕ):ℝ:=
  (∑i:Fin q,∑j:Fin (width q i),g i j*(block₀ p i (2*j) (q-i) (2*(6-q)):ℝ))+
  ∑j:Fin (6-q),g q j*(block₀ p q (2*j) 0 (2*(6-q)):ℝ)
def drive (p:ℚ) (g:ℕ→ℕ→ℝ) (q:ℕ):ℝ:=(source₀ p q (2*(6-q)):ℝ)-background p g q
def coupling (p:ℚ) (q i:ℕ):ℝ:=(block₀ p i (2*(6-i)) (q-i) (2*(6-q)):ℝ)
def head (p:ℚ) (q:ℕ):ℝ:=(head₀ p q (2*(6-q)):ℝ)
def response (p:ℚ) (x:ℕ→ℝ) (q:ℕ):ℝ:=(∑i:Fin q,x i*coupling p q i)+x q*head p q
def old (p:ℚ) (i j:ℕ):ℝ:=(MellinOddKKFifthTriangle.table p i j:ℝ)

theorem width_eq {q i:ℕ} (hq:q≤6) (hi:i≤q):width q i=6-i :=by unfold width;omega

theorem background_eq {p:ℚ} {g g':ℕ→ℕ→ℝ} (agree:∀i j,i+j≤5→g i j=g' i j)
    {q:ℕ} (hq:q≤6):background p g q=background p g' q :=by
  have R (i:Fin q) (j:Fin (width q i)):g i j=g' i j:=by
    have hi:=i.isLt;have hj:=j.isLt;unfold width at hj
    exact agree i j (by omega)
  have A (j:Fin (6-q)):g q j=g' q j:=agree q j (by have:=j.isLt;omega)
  simp only [background,R,A]

theorem measured {p:ℚ} {g:ℕ→ℕ→ℝ} (H:Expansion 6 p g) {q:ℕ} (hq:q≤6):
    drive p g q=response p (fun i=>g i (6-i)) q :=by
  have K:=H q (6-q) (by omega) hq
  have split (i:Fin q):
      (∑j:Fin (6-q+(q-i.val)+1),g i j*(block₀ p i (2*j) (q-i) (2*(6-q)):ℝ))=
      (∑j:Fin (width q i),g i j*(block₀ p i (2*j) (q-i) (2*(6-q)):ℝ))+
       g i (6-i)*coupling p q i :=by
    rw [Fin.sum_univ_castSucc]
    have w:6-q+(q-i.val)=6-i.val:=by have:=i.isLt;omega
    simp only [Fin.val_castSucc,Fin.val_last,coupling]
    exact congrArg (fun v=> (∑j:Fin (width q i),g i j*(block₀ p i (2*j) (q-i) (2*(6-q)):ℝ))+v)
      (by rw [w])
  simp_rw [split] at K
  rw [Finset.sum_add_distrib] at K
  unfold drive background response head
  linarith only [K]

theorem with_fifth {p:ℚ} {g:ℕ→ℕ→ℝ} (H:Expansion 6 p g)
    (lower:∀i j,i+j≤5→g i j=old p i j) {q:ℕ} (hq:q≤6):
    drive p (old p) q=response p (fun i=>g i (6-i)) q :=by
  have e:=measured H hq
  simpa only [drive,background_eq lower hq] using e

theorem nonzero {p:ℚ} (hp:1<p) (q:ℕ):head p q≠0:=by
  unfold head
  exact_mod_cast MellinOddKKUndividedWardScore.no_head_zero hp q (2*(6-q))

def invert (p:ℚ) (y:ℕ→ℝ) (q:ℕ):ℝ:=
  (y q-∑i:Fin q,invert p y i*coupling p q i)/head p q
termination_by q
decreasing_by exact i.isLt

theorem invert_ward {p:ℚ} (hp:1<p) (y:ℕ→ℝ) (q:ℕ):
    response p (invert p y) q=y q :=by
  unfold response
  rw [invert.eq_1 p y q,div_mul_cancel₀ _ (nonzero hp q)]
  ring

theorem unique {p:ℚ} (hp:1<p) {x y:ℕ→ℝ} {q:ℕ}
    (H:∀i,i≤q → response p x i=y i):x q=invert p y q :=by
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    rw [invert.eq_1]
    apply (eq_div_iff (nonzero hp q)).2
    have low (i:Fin q):x i=invert p y i:=
      ih i i.isLt (fun j hj=>H j (hj.trans i.isLt.le))
    have E:=H q le_rfl
    simp only [response,low] at E
    linarith only [E]

/-- All seven numbers, including the final scalar, can be expressed
directly in terms of the original measured source and the fifth
triangle alone. This does not interpolate their charge dependence. -/
theorem physical {p:ℚ} (hp:1<p) (lower:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    {q:ℕ} (hq:q≤6):(spectrum p q (6-q):ℝ)=invert p (drive p (old p)) q :=by
  refine unique hp (x:=fun i=>(spectrum p i (6-i):ℝ)) ?_
  intro i hi
  exact (with_fifth (MellinOddKKSixthFiniteSource.built hp 6)
    (fun a b d=>by unfold old;rw [lower a b d]) (hi.trans hq)).symm

#print axioms physical
end
end AdS4CFT3.MellinOddKKSixthWardShell
