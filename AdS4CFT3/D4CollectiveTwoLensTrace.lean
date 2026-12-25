import AdS4CFT3.D4CollectiveLensSeparators

/-! # Weyl-invariant tomography of two unordered ABJM eigenvalues

Labeling the two diagonal branes was never a gauge-invariant
measurement. Trace the actual color matrices of the degree-k
holomorphic modes, and trace their pairwise products. Together
they separate unordered pairs of Z_k orbits, including coincident
eigenvalues and cone vertices. The mixed second traces are needed
to synchronize the same Weyl swap across all flavor coordinates.
This is a classical diagonal-branch result, not an assertion
about the complete noncommutative chiral ring. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveTwoLensTrace
open Matrix
open D4CollectiveSupercurrentColor (Color F)
open D4CollectiveCSDiagonalVacua (V vacuum)
open D4CollectiveHopfGap (sameOrbifold)
open D4CollectiveLensSeparators (table mode_entry separates)
abbrev Slot := F×F

/-- No spectral reconstruction theorem is assumed. Equal first and
second moments determine the signed difference up to one common
sign; independently swapping each measured coordinate is invalid. -/
theorem tensor_square {ι : Type*} (x y : ι→ℂ)
    (h : ∀ i j,x i*x j=y i*y j) : x=y ∨ x= -y := by
  by_cases z:x=0
  · left;subst x;funext i
    have e:=h i i;simp at e
    simpa [eq_comm] using e
  · obtain ⟨j,n⟩:∃ j,x j≠0:=by by_contra! a;exact z (funext a)
    have jj:(x j)^2=(y j)^2:=by simpa [pow_two] using h j j
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp jj with plus|minus
    · left;funext i;apply mul_right_cancel₀ n
      rw [h i j,plus]
    · right;funext i;change x i= -y i
      apply mul_right_cancel₀ n
      rw [h i j,minus];ring

def first {ι : Type*} (a b : ι→ℂ) (i : ι) := a i+b i
def second {ι : Type*} (a b : ι→ℂ) (i j : ι) := a i*a j+b i*b j

theorem moment_identity {ι : Type*} (a b : ι→ℂ) (i j : ι) :
    (a i-b i)*(a j-b j)=2*second a b i j-first a b i*first a b j := by
  unfold first second;ring

theorem moments_iff {ι : Type*} (a b c d : ι→ℂ) :
    ((∀ i,first a b i=first c d i) ∧ (∀ i j,second a b i j=second c d i j)) ↔
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · rintro ⟨s,t⟩
    have h (i j : ι) :(a-b) i*(a-b) j=(c-d) i*(c-d) j:=by
      simp only [Pi.sub_apply,moment_identity,s,t]
    rcases tensor_square (a-b) (c-d) h with h|h
    · left
      constructor <;> funext i <;> have S:=s i <;> unfold first at S <;>
        have D:=congrFun h i <;> simp only [Pi.sub_apply] at D
      · linear_combination (S+D)/2
      · linear_combination (S-D)/2
    · right
      constructor <;> funext i <;> have S:=s i <;> unfold first at S <;>
        have D:=congrFun h i <;> simp only [Pi.sub_apply,Pi.neg_apply] at D
      · linear_combination (S+D)/2
      · linear_combination (S-D)/2
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨fun _=>rfl,fun _ _=>rfl⟩
    · exact ⟨fun _=>add_comm _ _,fun _ _=>add_comm _ _⟩

def probe (n : ℕ) (a : V) (p : Slot):=table n a p.1 p.2
def colorWord (n : ℕ) (a b : V) (p : Slot) :=
  vacuum a b p.1*(vacuum a b p.2)^n

theorem word_diagonal (n : ℕ) (a b : V) (p : Slot) :
    colorWord n a b p=diagonal ![probe n a p,probe n b p] := by
  rw [colorWord,vacuum,vacuum,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal]
  congr 1;funext k;fin_cases k <;> simp [probe,mode_entry]

def oneTrace (n : ℕ) (a b : V) (p : Slot) := (colorWord n a b p).trace
def twoTrace (n : ℕ) (a b : V) (p q : Slot) := (colorWord n a b p*colorWord n a b q).trace

theorem one_measures (n : ℕ) (a b : V) (p : Slot) :
    oneTrace n a b p=first (probe n a) (probe n b) p := by
  simp [oneTrace,first,word_diagonal,Matrix.trace,Fin.sum_univ_two]

theorem two_measures (n : ℕ) (a b : V) (p q : Slot) :
    twoTrace n a b p q=second (probe n a) (probe n b) p q := by
  simp [twoTrace,second,word_diagonal,Matrix.diagonal_mul_diagonal,Matrix.trace,Fin.sum_univ_two]

theorem equivalent_probe (n : ℕ) (a b : V) : probe n a=probe n b ↔ sameOrbifold (n+1) a b := by
  rw [← separates]
  constructor
  · intro h;ext i j;exact congrFun h (i,j)
  · intro h;funext p;unfold probe;rw [h]

/-- One-body and two-body trace data of the *actual unlabelled*
commuting color matrices recover the symmetric product point.
No chart nonvanishing or genericity hypotheses are needed. -/
theorem exact_unordered (n : ℕ) (a b c d : V) :
    ((∀ p,oneTrace n a b p=oneTrace n c d p) ∧ (∀ p q,twoTrace n a b p q=twoTrace n c d p q)) ↔
      (sameOrbifold (n+1) a c ∧ sameOrbifold (n+1) b d) ∨
        (sameOrbifold (n+1) a d ∧ sameOrbifold (n+1) b c) := by
  simp only [one_measures,two_measures,moments_iff,equivalent_probe]

theorem traces_commute (n : ℕ) (a b : V) (p q : Slot) :
    twoTrace n a b p q=twoTrace n a b q p := by apply Matrix.trace_mul_comm

end AdS4CFT3.D4CollectiveTwoLensTrace
#print axioms AdS4CFT3.D4CollectiveTwoLensTrace.moments_iff
#print axioms AdS4CFT3.D4CollectiveTwoLensTrace.exact_unordered
