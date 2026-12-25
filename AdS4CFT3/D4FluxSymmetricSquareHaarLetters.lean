import AdS4CFT3.D4FluxUnitChargeScalarPair
import AdS4CFT3.D4FluxPerturbativeFirstLetters
import AdS4CFT3.D4FluxDoubleChargeWeylMoments

/-! # Cycle-index expression for two bosons in the full matrix bifundamental

The coefficient of two quanta in the product over actual scalar
weights is the sum of the identity and exchange contractions,
divided by two. This is proved from their independently truncated
geometric factors. For a repeated rank-two color block the
flavor and node moments separate, including winding-two traces;
thus the second contraction has the opposite sign at each node
after imposing the determinant gauge character. -/
noncomputable section
namespace AdS4CFT3.D4FluxSymmetricSquareHaarLetters
open MeasureTheory
open scoped ComplexConjugate
open D4FluxUnitChargeScalarPair (boson degree)
open D4FluxPerturbativeFirstLetters (normalized first)
open D4FluxUnitaryBlockDenominator (ratio)
open D4FluxIndexHaarProjection (Holonomy)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxResidualWeylAlternant (wave)
open D4FluxUnitaryMesonColorTrace (node)
open D4FluxDoubleChargeWeylMoments (traces)
def sequence {I:Type*} (S:Finset I) (w:I→ℂ):Polynomial ℂ:=∏i∈S,boson 2 (w i)
theorem zero {I:Type*} (S:Finset I) (w:I→ℂ):(sequence S w).coeff 0=1:=by
  apply normalized;intro i;simp [degree]
theorem one {I:Type*} (S:Finset I) (w:I→ℂ):(sequence S w).coeff 1=∑i∈S,w i:=by
  unfold sequence;rw [first];simp [degree];intro i;simp [degree]
theorem cycle_index {I:Type*} (S:Finset I) (w:I→ℂ):
    2*(sequence S w).coeff 2=(∑i∈S,w i)^2+∑i∈S,w i^2 := by
  classical
  induction S using Finset.induction with
  | empty=>
    simp only [sequence,Finset.prod_empty,Finset.sum_empty,Polynomial.coeff_one];norm_num
  | insert i S N ih=>
    have E:sequence (insert i S) w=boson 2 (w i)*sequence S w:=by simp [sequence,N]
    rw [E,D4FluxPerturbativeColorPolynomials.second _ _ (by simp [degree]) (zero S w),
      one,Finset.sum_insert N,Finset.sum_insert N]
    simp only [degree,le_refl,ite_true,show 1≤2 by decide,pow_one]
    linear_combination ih
abbrev Oscillators:=Fin 2×Fin 2×Bool
def weight (r:ℂ) (x:Holonomy (Color 2)) (a:Oscillators):ℂ:=
  (if a.2.2 then r else r⁻¹)*RankOneBF.ch 1 (x (true,a.2.1)-x (false,a.1))
def total (r:ℂ) (x:Holonomy (Color 2)):Polynomial ℂ:=sequence Finset.univ (weight r x)
theorem linear (r:ℂ) (x:Holonomy (Color 2)):
    (∑a:Oscillators,weight r x a)=
      (r+r⁻¹)*conj (wave (x (false,0))+wave (x (false,1)))*(wave (x (true,0))+wave (x (true,1))) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,weight,ratio,map_add,Bool.false_eq_true,ite_false,ite_true];ring
theorem winding (r:ℂ) (x:Holonomy (Color 2)):
    (∑a:Oscillators,(weight r x a)^2)=(r^2+(r⁻¹)^2)*conj (traces true (node false x))*traces true (node true x) := by
  simp only [traces,node,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,weight,ratio,map_add,map_pow,Bool.false_eq_true,ite_false,ite_true];ring
theorem physical (r:ℂ) (x:Holonomy (Color 2)):
    2*(total r x).coeff 2=
      (r+r⁻¹)^2*conj (traces false (node false x))*traces false (node true x)+
      (r^2+(r⁻¹)^2)*conj (traces true (node false x))*traces true (node true x) := by
  rw [total,cycle_index,linear,winding];simp only [traces,node,Bool.false_eq_true,ite_false,ite_true,map_pow,map_add];ring
end AdS4CFT3.D4FluxSymmetricSquareHaarLetters
#print axioms AdS4CFT3.D4FluxSymmetricSquareHaarLetters.physical
