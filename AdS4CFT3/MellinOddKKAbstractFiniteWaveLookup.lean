import Mathlib.Data.Rat.Lemmas
/-!
# Exact abstract finite lookup compatibility

An arbitrary function of the even-wave displacement is looked up
at the six or five allowed labels, and is zero outside its physical
support. This is a universal exact table lemma; no physical wave
value or numerical spin is evaluated.
-/
namespace AdS4CFT3.MellinOddKKAbstractFiniteWaveLookup

def six (F:ℕ→ℚ):ℕ→ℚ
  | 0=>F 0
  | 1=>F 1
  | 2=>F 2
  | 3=>F 3
  | 4=>F 4
  | 5=>F 5
  | _=>0

def five (F:ℕ→ℚ):ℕ→ℚ
  | 0=>F 0
  | 1=>F 1
  | 2=>F 2
  | 3=>F 3
  | 4=>F 4
  | _=>0

theorem six_eq (F:ℕ→ℚ) (Z:∀n:ℕ,F (n+6)=0) (k:ℕ):six F k=F k:=
  match k with
  | 0=>rfl
  | 1=>rfl
  | 2=>rfl
  | 3=>rfl
  | 4=>rfl
  | 5=>rfl
  | n+6=>(Z n).symm

theorem five_eq (F:ℕ→ℚ) (Z:∀n:ℕ,F (n+5)=0) (k:ℕ):five F k=F k:=
  match k with
  | 0=>rfl
  | 1=>rfl
  | 2=>rfl
  | 3=>rfl
  | 4=>rfl
  | n+5=>(Z n).symm

#print axioms six_eq
#print axioms five_eq
end AdS4CFT3.MellinOddKKAbstractFiniteWaveLookup
