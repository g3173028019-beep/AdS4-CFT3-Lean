import AdS4CFT3.D4CollectiveCurrentShortening

/-! # Translation-completed rank-two short-multiplet character

Use one complex orientation of the 3D N=6 extra-current multiplet.
At ∆=1,3/2,2,5/2 the conformal-primary spin multiplicities are
respectively 10 scalars, 15 spinors, 10 scalars plus 6 vectors,
and one spin-3/2 current (Shan Hu, arXiv:2110.01335v3, eq. 10.36).
Use the standard local conformal-module input: translations commute,
the six vectors and the supercurrent have precisely their divergence
nulls, and the other listed conformal primaries have no translation
nulls. These hypotheses should not be confused with proving the full
interacting ABJM superalgebra on a bare determinant.

The momentum quotient ranks themselves were derived previously.
We now give coefficients at *all* descendant orders and the reduced
character left after removing the three translation denominators.
Evaluating its two parity numerators at one gives 32 and 32, in contrast
to counting the raw 38 and 34 conformal-primary spin components; it
does not say that the CFT has a finite number of local descendants.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveQuartetCharacter
open D4CollectiveCurrentShortening (multiplicity vector spinor)

def even : ℕ→ℕ
  | 0=>10
  | m+1=>10*D4CollectiveCurrentShortening.multiplicity (m+1)+10*D4CollectiveCurrentShortening.multiplicity m+6*vector m

def odd : ℕ→ℕ
  | 0=>30
  | m+1=>30*D4CollectiveCurrentShortening.multiplicity (m+1)+spinor m

theorem even_count (m : ℕ) : even m+6=16*(m+1)^2 := by
  cases m with
  | zero=>rfl
  | succ m=>
    have a:=D4CollectiveCurrentShortening.triangular m
    have b:=D4CollectiveCurrentShortening.triangular (m+1)
    rw [even,D4CollectiveCurrentShortening.all_vector]
    ring_nf at a b ⊢;omega

theorem odd_count (m : ℕ) : odd m+2=16*(m+1)*(m+2) := by
  cases m with
  | zero=>rfl
  | succ m=>
    have a:=D4CollectiveCurrentShortening.triangular (m+1)
    rw [odd,D4CollectiveCurrentShortening.all_spinor]
    ring_nf at a ⊢;omega

theorem first_modes :
    even 0=10 ∧ odd 0=30 ∧ even 1=58 ∧ odd 1=94 ∧ even 2=138 ∧ odd 2=190 := by
  have a:=even_count 0;have b:=odd_count 0;have c:=even_count 1;have e:=odd_count 1
  have f:=even_count 2;have g:=odd_count 2
  norm_num at a b c e f g;omega

def difference (a : ℕ→ℤ) : ℕ→ℤ
  | 0=>a 0
  | n+1=>a (n+1)-a n

def reduced (a : ℕ→ℕ) := difference (difference (difference (fun m=>(a m:ℤ))))

theorem difference_three (a : ℕ→ℤ) (m : ℕ) :
    difference (difference (difference a)) (m+3)=
      a (m+3)-3*a (m+2)+3*a (m+1)-a m := by simp only [difference];ring

theorem even_int (m : ℕ) : (even m:ℤ)=16*((m:ℤ)+1)^2-6 := by
  exact eq_sub_of_add_eq (by exact_mod_cast even_count m)

theorem odd_int (m : ℕ) : (odd m:ℤ)=16*((m:ℤ)+1)*((m:ℤ)+2)-2 := by
  have e:=odd_count m; exact eq_sub_of_add_eq (by exact_mod_cast e)

theorem numerators (m : ℕ) :
    reduced even m=(match m with | 0=>10 | 1=>28 | 2=> -6 | _=>0) ∧
    reduced odd m=(match m with | 0=>30 | 1=>4 | 2=> -2 | _=>0) := by
  rcases m with _|m
  · norm_num [reduced,difference,even,odd]
  rcases m with _|m
  · simp only [reduced,difference,even_int,odd_int];norm_num
  rcases m with _|m
  · simp only [reduced,difference,even_int,odd_int];norm_num
  · change difference (difference (difference (fun n=>(even n:ℤ)))) (m+3)=0 ∧
      difference (difference (difference (fun n=>(odd n:ℤ)))) (m+3)=0
    simp only [difference_three,even_int,odd_int,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    constructor <;> ring

/-- In the half-dimension fugacity t, the bosonic/fermionic
numerators and the parity supertrace use one denominator (1−t²)³. -/
def bosNumerator {R : Type*} [CommRing R] (t : R) := 10+28*t^2-6*t^4
def fermNumerator {R : Type*} [CommRing R] (t : R) := 30*t+4*t^3-2*t^5

theorem corrected_multiplicity :
    bosNumerator (1:ℤ)=32 ∧ fermNumerator (1:ℤ)=32 := by
  norm_num [bosNumerator,fermNumerator]

theorem supernumerator {R : Type*} [CommRing R] (t : R) :
    bosNumerator t-fermNumerator t=(1-t)^3*(10-2*t^2) := by
  unfold bosNumerator fermNumerator; ring

/-- Unlike an interacting refined index, this is the signed,
translation-completed *ordinary* conformal character. The t→1
finite value follows only after the common denominator is restored. -/
theorem signed_character {K : Type*} [Field K] (t : K) (minus:t≠1) (plus:t≠ -1) :
    (bosNumerator t-fermNumerator t)/(1-t^2)^3=(10-2*t^2)/(1+t)^3 := by
  have a : 1-t≠0 := sub_ne_zero.mpr minus.symm
  have b : 1+t≠0 := by intro e;apply plus;linear_combination e
  rw [supernumerator,show 1-t^2=(1-t)*(1+t) by ring]
  field_simp

theorem regular_diagonal : (10-2*(1:ℚ)^2)/(1+1)^3=1 := by norm_num

end AdS4CFT3.D4CollectiveQuartetCharacter
#print axioms AdS4CFT3.D4CollectiveQuartetCharacter.numerators
#print axioms AdS4CFT3.D4CollectiveQuartetCharacter.signed_character
