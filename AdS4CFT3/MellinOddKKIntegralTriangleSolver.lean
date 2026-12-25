import AdS4CFT3.MellinOddKKIntegerReplay
/-!
# Constructive integer-charge primary extraction at unrestricted twist

There are no proposed weights in this evaluator. At each radial/spin
cell it subtracts all earlier ancestors with the exact integer-angular
projection, and divides by the physical head. It is used to synthesize
candidate higher edge rows before a *separate* universal interpolation
proof. A numerical solution is not itself a variable-charge certificate.
-/
namespace AdS4CFT3.MellinOddKKIntegralTriangleSolver
open Finset
open MellinOddKKChargeReadout (spectrum source₀ head₀)
open MellinOddKKIntegerReplay (block block_exact)
open MellinOddKKTriangularReplay (addTerms)
def finSum : (n:ℕ)→(Fin n→ℚ)→ℚ
  | 0,_=>0
  | n+1,g=>finSum n (fun i=>g i.castSucc)+g (Fin.last n)

theorem finSum_spec (n:ℕ) (g:Fin n→ℚ):finSum n g=∑i:Fin n,g i := by
  induction n with
  | zero=>simp [finSum]
  | succ n ih=>rw [finSum,Fin.sum_univ_castSucc,ih]

def solve (p q l:ℕ):ℚ:=
  (source₀ p q (2*l) -
    finSum q (fun i=>finSum (l+(q-i.val)+1) (fun j=>solve p i j*block p i (2*j) (q-i) (2*l))) -
    finSum l (fun j=>solve p q j*block p q (2*j) 0 (2*l))) / head₀ p q (2*l)
termination_by (q,l)
decreasing_by
  all_goals first | apply Prod.Lex.left;exact Fin.is_lt _ | apply Prod.Lex.right;exact Fin.is_lt _

theorem solves (p q l:ℕ):solve p q l=spectrum p q l := by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      rw [solve,MellinOddKKChargeReadout.spectrum]
      have r (i:Fin q) (k:ℕ):solve p i k=spectrum p i k:=iq i i.isLt k
      have s (j:Fin l):solve p q j=spectrum p q j:=il j j.isLt
      simp only [finSum_spec,r,s,block_exact]

/-- A table built by increasing q and then increasing l. Missing array
entries use zero only off the requested triangle. -/
def retrieve (t:Array (Array ℚ)) (q l:ℕ):ℚ:=(t[q]?.getD #[])[l]?.getD 0

def fill (p D:ℕ):Array (Array ℚ):=Id.run do
  let mut t:Array (Array ℚ):=#[]
  for q in [:D+1] do
    let mut row:Array ℚ:=#[]
    for l in [:D-q+1] do
      let low:=addTerms (fun i=>addTerms (fun j=>retrieve t i j*block p i (2*j) (q-i) (2*l))
        (l+(q-i)+1)) q
      let ang:=addTerms (fun j=>row[j]?.getD 0*block p q (2*j) 0 (2*l)) l
      row:=row.push ((source₀ p q (2*l)-low-ang)/head₀ p q (2*l))
    t:=t.push row
  return t

/-- The fast mutable array is merely a proposal. This check recovers
semantic correctness through the proven triangular replay theorem. -/
def agrees (p D:ℕ) (t:Array (Array ℚ)):Prop:=∀q l:Fin (D+1),q.val+l.val≤D →
    MellinOddKKTriangularReplay.cell p (retrieve t) q l=retrieve t q l
instance (p D:ℕ) (t:Array (Array ℚ)):Decidable (agrees p D t):=inferInstanceAs (Decidable (∀q l:Fin (D+1),_))

theorem from_array {p D:ℕ} {t:Array (Array ℚ)} (ok:agrees p D t) (q l:ℕ) (bound:q+l≤D):
    retrieve t q l=spectrum p q l :=
  (MellinOddKKTriangularReplay.replay p D (retrieve t)
    (fun i j e=>ok ⟨i,by omega⟩ ⟨j,by omega⟩ e) q l bound).symm

#print axioms solves
end AdS4CFT3.MellinOddKKIntegralTriangleSolver
