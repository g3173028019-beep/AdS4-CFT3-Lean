import AdS4CFT3.MellinOddKKChargeReadout
import AdS4CFT3.MellinOddKKThirdEdgeShape
/-!
# Local replay certificates for the first spin-six/twist-three triangle

Rather than evaluating the entire recursive solver separately at each
cell, a candidate triangular table can be certified by checking a finite
list of *local residuals*. This is sound because every contributing
ancestor remains in q+l≤D and has strictly smaller lexicographic index.
The implementation uses native Nat-index recursion for the finite sums;
the correctness theorem is an exact statement about the original
four-index CFT recursion at the fixed rational charge.
-/
namespace AdS4CFT3.MellinOddKKTriangularReplay
open Finset MellinOddKKChargeCircuit
open MellinChargeGermCertificate (Entry)
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)

def addTerms (v:ℕ→ℚ): ℕ→ℚ
  | 0=>0
  | n+1=>addTerms v n + v n

theorem addTerms_fin (v:ℕ→ℚ) (n:ℕ):addTerms v n=∑i:Fin n,v i := by
  induction n with
  | zero=>simp [addTerms]
  | succ n ih=>rw [addTerms,Fin.sum_univ_castSucc,ih];rfl

/-- Off-diagonal ancestors come from lower radial shells or lower spin
at the current shell; the current unknown appears only in the head. -/
def cell (p:ℚ) (g:ℕ→ℕ→ℚ) (q l:ℕ):ℚ :=
  let U:=Entry.lit p
  ((source U q (2*l)).phys p -
    addTerms (fun i=>addTerms (fun j=>g i j*(block U i (2*j) (q-i) (2*l)).phys p)
      (l+(q-i)+1)) q -
    addTerms (fun j=>g q j*(block U q (2*j) 0 (2*l)).phys p) l) / (head U q (2*l)).phys p

theorem replay (p:ℚ) (D:ℕ) (g:ℕ→ℕ→ℚ)
    (H:∀q l,q+l≤D→cell p g q l=g q l) :
    ∀q l,q+l≤D→spectrum p q l=g q l := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q iq =>
    intro l
    induction l using Nat.strong_induction_on with
    | ind l il =>
      intro E
      rw [←H q l E,MellinOddKKChargeReadout.spectrum,cell]
      simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
      have L (i:Fin q) (j:Fin (l+(q-i.val)+1)) : spectrum p i j=g i j :=
        iq i i.isLt j (by have :=j.isLt;have:=i.isLt;omega)
      have A (j:Fin l):spectrum p q j=g q j:=il j j.isLt (by have:=j.isLt;omega)
      simp only [L,A]

/-- The rational candidates include all spin-six, spin-four and spin-two
ancestors needed by the third scalar row. No cell outside the finite
triangle is used, regardless of the arbitrary zero default. -/
def proposed (p:ℚ) : ℕ→ℕ→ℚ
  | 0,0=>1
  | 0,1=>8*p*(p+2)/(3*(p+1)*(p+3))
  | 0,2=>128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))
  | 1,0=>2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7))
  | 1,1=>16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11))
  | 2,0=>2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11))
  | 0,3=>1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) /
        (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11))
  | 1,2=>256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/
        (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15))
  | 2,1=>16*(p-1)*(p+2)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/
        (21*(p+3)*(p+5)*(p+7)*(2*p+13)*(2*p+15))
  | 3,0=>MellinOddKKThirdEdgeShape.thirdPrimary p
  | _,_=>0

def consistentCell (p:ℚ) (q l:ℕ):Prop := cell p (proposed p) q l=proposed p q l
instance (p:ℚ) (q l:ℕ):Decidable (consistentCell p q l):=inferInstanceAs (Decidable (_=_))

/-- In applications it is enough to certify ten nonsingular scalar
checks at a fixed charge, not an unbounded recursive proposition. -/
theorem finite_three {p:ℚ}
    (h:∀q l:Fin 4,q.val+l.val≤3→consistentCell p q l) :
    ∀q l,q+l≤3→spectrum p q l=proposed p q l :=
  replay p 3 (proposed p) (fun q l e=>h ⟨q,by omega⟩ ⟨l,by omega⟩ e)

#print axioms finite_three
end AdS4CFT3.MellinOddKKTriangularReplay
