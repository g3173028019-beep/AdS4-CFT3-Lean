import AdS4CFT3.MellinOddKKConnectedChargeData
/-!
# Logarithmic connected radial data through order six
The finite table is the ordinary moment-to-cumulant partition
polynomial, used as an invariant of projected OPE weights. These
weights need not form a probability distribution. The construction
admits all denominator and numerator cancellations before taking a
large-charge limit; powers of p are not subtracted numerically.
-/
namespace AdS4CFT3.MellinOddKKConnectedMomentCircuit
open MellinMixedKKAngularMomentPrimitive (Row add scale product)
open MellinOddKKConnectedJetAlgebra (Rep)
open MellinOddKKConnectedChargeData (chart rawJet)
abbrev Term := ℚ × List ℕ
def terms : ℕ → List Term
  | 1=>[(1,[1])]
  | 2=>[(-1,[1,1]),(1,[2])]
  | 3=>[(2,[1,1,1]),(-3,[1,2]),(1,[3])]
  | 4=>[(-6,[1,1,1,1]),(12,[1,1,2]),(-4,[1,3]),(-3,[2,2]),(1,[4])]
  | 5=>[(24,[1,1,1,1,1]),(-60,[1,1,1,2]),(20,[1,1,3]),(30,[1,2,2]),(-5,[1,4]),(-10,[2,3]),(1,[5])]
  | 6=>[(-120,[1,1,1,1,1,1]),(360,[1,1,1,1,2]),(-120,[1,1,1,3]),(-270,[1,1,2,2]),(30,[1,1,4]),(120,[1,2,3]),(-6,[1,5]),(30,[2,2,2]),(-15,[2,4]),(-10,[3,3]),(1,[6])]
  | _=>[]
def monomial (m:ℕ→ℝ) : List ℕ → ℝ
  | []=>1
  | i::r=>m i*monomial m r
def expression (m:ℕ→ℝ) : List Term → ℝ
  | []=>0
  | (w,r)::more=>(w:ℝ)*monomial m r+expression m more
def conn (q:ℕ) (m:ℕ→ℝ) : ℝ :=expression m (terms q)
noncomputable def flat (q l:ℕ) (t:ℝ) : ℝ :=conn q (fun k=>chart k l t)

/-- For q=1…6 this is precisely the recursion obtained by taking
the logarithm of the normalized exponential generating series. -/
theorem recursion (m:ℕ→ℝ) {q:ℕ} (hq:q<6) :
    conn (q+1) m=m (q+1)-∑i:Fin q,((q.choose i:ℕ):ℝ)*conn (i.val+1) m*m (q-i.val) := by
  interval_cases q <;> norm_num [conn,terms,expression,monomial,Fin.sum_univ_succ,Nat.choose] <;> ring

def folded (l:ℕ) : List ℕ → Row
  | []=>[1]
  | i::r=>(product (rawJet i l) (folded l r)).take 7
def combine (l:ℕ) : List Term → Row
  | []=>[0]
  | (w,r)::more=>(add (scale w (folded l r)) (combine l more)).take 7
def digits (q l:ℕ) : Row := combine l (terms q)
def small (q:ℕ) (ls:List ℕ) : Prop := ∀i∈ls,i≤q
def six (q:ℕ) (ts:List Term) : Prop := ∀t∈ts,small q t.2
theorem exact_degrees : ∀q:Fin 7,six q (terms q) := by
  intro q;fin_cases q <;> norm_num [six,small,terms] <;> aesop
theorem fold_correct {q l:ℕ} (d:q+l≤6) (r:List ℕ) (bounded:small q r) :
    Rep 7 (folded l r) (fun t=>monomial (fun k=>chart k l t) r) := by
  induction r with
  | nil=>simpa only [folded,monomial,Rat.cast_one] using MellinOddKKConnectedJetAlgebra.scalar 7 1
  | cons i r ih=>
    have hi:i≤q:=bounded i (by simp)
    exact MellinOddKKConnectedJetAlgebra.mul (MellinOddKKConnectedChargeData.measured_jet (by omega))
      (ih (fun j hj=>bounded j (List.mem_cons_of_mem _ hj)))
theorem combine_correct {q l:ℕ} (d:q+l≤6) (ts:List Term) (bounded:six q ts) :
    Rep 7 (combine l ts) (fun t=>expression (fun k=>chart k l t) ts) := by
  induction ts with
  | nil=>simpa only [combine,expression,Rat.cast_zero] using MellinOddKKConnectedJetAlgebra.scalar 7 0
  | cons t ts ih=>
    rcases t with ⟨w,r⟩
    exact MellinOddKKConnectedJetAlgebra.plus
      (MellinOddKKConnectedJetAlgebra.smul w (fold_correct d r (bounded ⟨w,r⟩ (by simp))))
      (ih (fun s hs=>bounded s (List.mem_cons_of_mem _ hs)))
theorem jet {q l:ℕ} (d:q+l≤6) : Rep 7 (digits q l) (flat q l) :=
  combine_correct d (terms q) (exact_degrees ⟨q,by omega⟩)

#print axioms recursion
#print axioms jet
end AdS4CFT3.MellinOddKKConnectedMomentCircuit
