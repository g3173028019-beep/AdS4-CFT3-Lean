import AdS4CFT3.M2HiggsRankTwoPBWLeading
import AdS4CFT3.M2HiggsRankTwoPhysicalQuantization
/-! # Leading symbols of genuine ordered microscopic operators
For degree n, read from shift d the coefficient of H^(n+d). Row
r=n+d, 0≤r≤2n, is the monomial x^(2n-r)y^r on the original centered
brane slice. This linear map discards strictly shorter words and
identifies the leading product of every ordered ket with its literal
classical moment product, not merely with an abstract list of degrees. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonShiftTrace.Letter MesonPBW M2HiggsRankTwo M2HiggsMixedTrace
open Finset

def layer (n:ℕ):Ops→ₗ[ℝ](Fin (2*n+1)→ℝ) where
  toFun T r:=(T.coeff (liftZ ((r.val:ℤ)-(n:ℤ)))).coeff r.val
  map_add' u v:=by funext r;simp [SkewMonoidAlgebra.coeff_add]
  map_smul' c u:=by funext r;simp [SkewMonoidAlgebra.coeff_smul]

theorem row_of_ordered_word (l:ℝ)(w:List Letter)(r:Fin (2*w.length+1)):
    layer w.length (w.map (generator l)).prod r=if r.val=yDeg w then topFactor w else 0:=by
  change ((w.map (generator l)).prod.coeff _).coeff r.val=_
  rw [word_op,read_term]
  have s:=(shift_from_symbol l w).1
  have d:=(ordered_word_top l w).2.1
  have c:=(ordered_word_top l w).2.2.1
  by_cases e:r.val=yDeg w
  · rw [if_pos e,if_pos (show (r.val:ℤ)-w.length=(word l w).1 by omega),e,←d];exact c
  · rw [if_neg e,if_neg (show (r.val:ℤ)-w.length≠(word l w).1 by omega)];simp

theorem strictly_shorter_vanishes (n:ℕ)(l:ℝ)(w:List Letter)(lt:w.length<n):
    layer n (w.map (generator l)).prod=0:=by
  funext r;change ((w.map (generator l)).prod.coeff _).coeff r.val=0
  rw [word_op,read_term]
  split_ifs with e
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have s:=(shift_from_symbol l w).1;have d:=(ordered_word_top l w).2.1
    omega
  · simp

def realizeLayer (n:ℕ)(c:Fin (2*n+1)→ℝ):Functions 2:=
  ∑r:Fin (2*n+1),MvPolynomial.C (c r:ℂ)*(gap false)^(2*n-r.val)*(gap true)^r.val

def classicalLetter:Letter→Functions 2 | .e=>coneE | .h=>coneH | .f=>coneF

theorem single_classical (a:Letter):classicalLetter a=
    MvPolynomial.C (weightInc a:ℂ)*(gap false)^(xInc a)*(gap true)^(yInc a):=by
  cases a <;>simp [classicalLetter,coneE,coneF,coneH,A,B,D,xInc,yInc,weightInc]

theorem classical_product (w:List Letter):(w.map classicalLetter).prod=
    MvPolynomial.C (topFactor w:ℂ)*(gap false)^(xDeg w)*(gap true)^(yDeg w):=by
  induction w with
  | nil=>simp [xDeg,yDeg,topFactor]
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons,ih,single_classical,xDeg,yDeg,topFactor,List.sum_cons,
      Complex.ofReal_mul,map_mul,pow_add]
    change (MvPolynomial.C (weightInc a:ℂ)*(gap false)^xInc a*(gap true)^yInc a)*
      (MvPolynomial.C (topFactor w:ℂ)*(gap false)^xDeg w*(gap true)^yDeg w)=_
    dsimp only [xDeg,yDeg,topFactor]
    ring

theorem ordered_symbol (l:ℝ)(w:List Letter):
    realizeLayer w.length (layer w.length (w.map (generator l)).prod)=(w.map classicalLetter).prod:=by
  let b:Fin (2*w.length+1):=⟨yDeg w,by have:=total_cover_degree w;omega⟩
  have deg:2*w.length-b.val=xDeg w:=by dsimp [b];have:=total_cover_degree w;omega
  rw [realizeLayer,Finset.sum_eq_single b]
  · rw [row_of_ordered_word,if_pos rfl,deg,classical_product]
  · intro i _ ne
    have dif:i.val≠yDeg w:=fun h=>ne (Fin.ext h)
    rw [row_of_ordered_word,if_neg dif];simp
  · simp

def quantumLetter (c:ℝ):Letter→Ops | .h=>M2Dunkl.hh c | .e=>M2Dunkl.ee | .f=>M2Dunkl.ff c
theorem original_quantum_letter (c:ℝ):quantumLetter c=generator (M2Dunkl.par c):=by
  funext a;cases a with
  | h=>exact M2Dunkl.hh_value c
  | e=>exact M2Dunkl.ee_value
  | f=>exact M2Dunkl.ff_value c

/-- At the physical c=−1/2, *every* original ordered rank-two moment
word has exactly its geometric Higgs chiral product as principal
symbol. The statement is insensitive to subleading ordered contacts. -/
theorem actual_microscopic_symbol (w:List Letter):
    realizeLayer w.length (layer w.length (w.map (quantumLetter (-1/2))).prod)=
      (w.map classicalLetter).prod:=by
  rw [original_quantum_letter,ordered_symbol]

#print axioms strictly_shorter_vanishes
#print axioms actual_microscopic_symbol
end AdS4CFT3.M2HiggsRankTwoPBW

