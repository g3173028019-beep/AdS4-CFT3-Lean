import AdS4CFT3.M2CherednikGeneratedPBW
import AdS4CFT3.M2CherednikWeylCoordinates
/-! # Exact finite contact recursion, before or after permutation crossings
Each power of a Dunkl generator differentiates the coefficient currently
present, or contributes a divided difference and rotates *all* internal
momentum indices. Keeping only the leading crossed term would miss the
latter branches. The following sparse recurrence retains every branch,
including the complex Cherednik parameter and the terminal permutation.
All equalities are in the actual polynomial action at finite rank. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D delta)
variable {N:ℕ}

def contactArray (c:ℂ)(i:Fin N)(u:Label N)(q:State N):Coefficients N:=
  Finsupp.single (u.1,prepend i u.2) q+Finsupp.single u (pderiv i q)-
    c • ∑j:Fin N,Finsupp.single ((Equiv.swap i j)*u.1,transported (Equiv.swap i j) u.2) (delta i j q)

theorem contact_readout (c:ℂ)(i:Fin N)(u:Label N)(q:State N):
    normalAction N c (contactArray c i u q)=D c i*normalTerm c u q:=by
  unfold contactArray
  simp only [map_add,map_sub,map_smul,map_sum,one_label]
  exact (left_momentum_entry c i u q).symm

def differentiated (c:ℂ)(i:Fin N)(B:Coefficients N):Coefficients N:=
  ∑u∈B.support,contactArray c i u (B u)
def positioned (p:State N)(B:Coefficients N):Coefficients N:=
  ∑u∈B.support,Finsupp.single u (p*B u)

theorem differentiated_readout (c:ℂ)(i:Fin N)(B:Coefficients N):
    normalAction N c (differentiated c i B)=D c i*normalAction N c B:=by
  rw [differentiated,map_sum,action_as_sum c B,mul_sum]
  exact sum_congr rfl (fun u _=>contact_readout c i u (B u))

theorem positioned_readout (c:ℂ)(p:State N)(B:Coefficients N):
    normalAction N c (positioned p B)=posOp p*normalAction N c B:=by
  rw [positioned,map_sum,action_as_sum c B,mul_sum]
  apply sum_congr rfl;intro u _
  rw [one_label,left_position_entry]

def sweep (c:ℂ):List (Fin N)→Coefficients N→Coefficients N
  | [],B=>B
  | i::l,B=>differentiated c i (sweep c l B)

theorem sweep_readout (c:ℂ)(l:List (Fin N))(B:Coefficients N):
    normalAction N c (sweep c l B)=momenta c l*normalAction N c B:=by
  induction l with
  | nil=>simp [sweep,momenta]
  | cons i l ih=>rw [sweep,momenta,differentiated_readout,ih,mul_assoc]

/-- The recurrence is independent of the ordering chosen for the multiset
of input momenta. This uses Dunkl flatness, rather than identifying the
term-by-term branching trees. -/
theorem sweep_multiset (c:ℂ){l r:List (Fin N)}(h:l.Perm r)(B:Coefficients N):
    sweep c l B=sweep c r B:=by
  apply faithful_normal_order c
  rw [sweep_readout,sweep_readout,reorder_colors c h]

def composeEntry (c:ℂ)(u:Label N)(p:State N)(B:Coefficients N):Coefficients N:=
  positioned p (sweep c (colorList u.2) (leftCoeffs u.1 B))

theorem composeEntry_readout (c:ℂ)(u:Label N)(p:State N)(B:Coefficients N):
    normalAction N c (composeEntry c u p B)=normalTerm c u p*normalAction N c B:=by
  rw [composeEntry,positioned_readout,sweep_readout,←left_weyl_coordinates]
  change _=(posOp p*momenta c (colorList u.2)*permOp u.1)*normalAction N c B
  simp only [mul_assoc]

/-- Finite sparse composition; no choice of an inverse of the polynomial
representation, existentially selected normal form or generic-parameter
continuation is involved. -/
def contactProduct (c:ℂ)(A B:Coefficients N):Coefficients N:=
  ∑u∈A.support,composeEntry c u (A u) B

theorem calculate_composition (c:ℂ)(A B:Coefficients N):
    normalAction N c (contactProduct c A B)=normalAction N c A*normalAction N c B:=by
  rw [contactProduct,map_sum,action_as_sum c A,sum_mul]
  exact sum_congr rfl (fun u _=>composeEntry_readout c u (A u) B)

theorem unique_calculated_product (c:ℂ)(A B C:Coefficients N):
    normalAction N c C=normalAction N c A*normalAction N c B ↔ C=contactProduct c A B:=by
  rw [←calculate_composition];exact (faithful_normal_order c).eq_iff

theorem contact_associates (c:ℂ)(A B C:Coefficients N):
    contactProduct c (contactProduct c A B) C=contactProduct c A (contactProduct c B C):=by
  apply faithful_normal_order c;simp only [calculate_composition,mul_assoc]

def labelUnit (N:ℕ):Coefficients N:=Finsupp.single (1,0) 1

theorem read_label_unit (c:ℂ):normalAction N c (labelUnit N)=1:=by
  rw [labelUnit,one_label]
  change posOp (1:State N)*momenta c (colorList (0:Exponent N))*permOp (1:Group N)=1
  simp [colorList,pos_one,perm_one,momenta]

theorem contact_units (c:ℂ)(A:Coefficients N):
    contactProduct c (labelUnit N) A=A ∧ contactProduct c A (labelUnit N)=A:=by
  constructor <;>apply faithful_normal_order c <;>simp [calculate_composition,read_label_unit]

theorem contact_left_linear (c z:ℂ)(A B C:Coefficients N):
    contactProduct c (A+z • B) C=contactProduct c A C+z • contactProduct c B C:=by
  apply faithful_normal_order c
  simp only [calculate_composition,map_add,map_smul,add_mul,smul_mul_assoc]

theorem contact_right_linear (c z:ℂ)(A B C:Coefficients N):
    contactProduct c A (B+z • C)=contactProduct c A B+z • contactProduct c A C:=by
  apply faithful_normal_order c
  simp only [calculate_composition,map_add,map_smul,mul_add,mul_smul_comm]

#print axioms calculate_composition
#print axioms contact_associates
#print axioms unique_calculated_product
end AdS4CFT3.M2CherednikPBW
