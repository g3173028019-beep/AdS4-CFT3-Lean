import AdS4CFT3.TwistedFlavorDoubleCoverFixedSum
import AdS4CFT3.TwistedFlavorFullPressure
/-! # Exact original uninserted index = recursively fixed sector + twice its free remainder
Only the order-two subgroup is used. It acts freely on its complement
even if the larger μ_(2κ) stabilizers are nontrivial there. It never
justifies replacing the remaining complex sum by its norm. The order used
to select one representative of each two-cycle has no physical content. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

def Unfixed (m k:ℕ)(τ:ℂ)(Y:Four):={o:Orbit (m+m) (2*k) τ Y//centerAt (minusCenter k) o≠o}
def unfixedFinite {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0):Fintype (Unfixed m k τ Y):=by
  letI :Finite (Orbit (m+m) (2*k) τ Y):=finite_support (by omega) yn;unfold Unfixed;exact Fintype.ofFinite _

theorem order_two_action {m k:ℕ}{τ:ℂ}{Y:Four}(x:Orbit (m+m) (2*k) τ Y):
    centerAt (minusCenter k) (centerAt (minusCenter k) x)=x:=by
  have e:minusCenter k*minusCenter k=1:=by apply Subtype.ext;change (-1:ℂˣ)*(-1)=1;rw [neg_mul_neg,one_mul]
  rw [center_comp,e,center_one]

def otherHalf {m k:ℕ}{τ:ℂ}{Y:Four}(q:Unfixed m k τ Y):Unfixed m k τ Y:=
  ⟨centerAt (minusCenter k) q.val,fun bad=>q.property ((order_two_action q.val).symm.trans bad).symm⟩
theorem other_involutive {m k:ℕ}{τ:ℂ}{Y:Four}:Function.Involutive (@otherHalf m k τ Y):=
  fun q=>Subtype.ext (order_two_action q.val)
theorem other_distinct {m k:ℕ}{τ:ℂ}{Y:Four}(q:Unfixed m k τ Y):otherHalf q≠q:=
  fun e=>q.property (congrArg Subtype.val e)
theorem other_weight {m k:ℕ}{τ:ℂ}{Y:Four}(q:Unfixed m k τ Y):weight (otherHalf q).val=weight q.val:=center_weight _ _

def transverseRow {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0)(q:Unfixed m k τ Y):ℂ:=by
  letI:Fintype (Unfixed m k τ Y):=unfixedFinite hk yn
  let E:=Fintype.equivFin (Unfixed m k τ Y)
  exact if E q<E (otherHalf q) then weight q.val else 0

theorem pair_transverse {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0)(q:Unfixed m k τ Y):
    transverseRow hk yn q+transverseRow hk yn (otherHalf q)=weight q.val:=by
  letI:Fintype (Unfixed m k τ Y):=unfixedFinite hk yn
  let E:=Fintype.equivFin (Unfixed m k τ Y)
  have diff:E q≠E (otherHalf q):=fun e=>other_distinct q (E.injective e).symm
  change (if E q<E (otherHalf q) then weight q.val else 0)+
    (if E (otherHalf q)<E (otherHalf (otherHalf q)) then weight (otherHalf q).val else 0)=_
  rw [other_involutive q,other_weight]
  rcases lt_or_gt_of_ne diff with h|h <;>simp [h,not_lt.mpr h.le]

def complementHalfSum {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0):ℂ:=by
  letI:Fintype (Unfixed m k τ Y):=unfixedFinite hk yn
  exact ∑q:Unfixed m k τ Y,transverseRow hk yn q

private theorem sum_inst_wt {α:Type}(f:α→ℂ)(i j:Fintype α):
    (@Finset.univ α i).sum f=(@Finset.univ α j).sum f:=by rw [Subsingleton.elim i j]

theorem complete_index_decomposition {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0):
    signedTotal (m+m) (2*k) τ Y (by omega) yn=
    reducedSectorSum (m:=m) (τ:=τ) hk yn+2*complementHalfSum (m:=m) (τ:=τ) hk yn:=by
  let X:=Orbit (m+m) (2*k) τ Y
  letI:Fintype X:=@Fintype.ofFinite _ (finite_support (by omega) yn)
  letI:Fintype (Fixed m k τ Y):=fixedFinite hk yn
  letI:Fintype (Unfixed m k τ Y):=unfixedFinite hk yn
  have split:(∑q:X,weight q)=fixedSectorSum (m:=m) (τ:=τ) hk yn+∑q:Unfixed m k τ Y,weight q.val:=by
    unfold fixedSectorSum
    apply Eq.trans (Fintype.sum_subtype_add_sum_subtype (fun q:X=>centerAt (minusCenter k) q=q) (fun q=>weight q)).symm
    exact congrArg₂ (·+·) (sum_inst_wt _ _ _) (sum_inst_wt _ _ _)
  let e:Equiv.Perm (Unfixed m k τ Y):=Function.Involutive.toPerm _ other_involutive
  have half:(∑q:Unfixed m k τ Y,weight q.val)=2*complementHalfSum (m:=m) (τ:=τ) hk yn:=by
    calc _=∑q:Unfixed m k τ Y,(transverseRow hk yn q+transverseRow hk yn (e q)):=sum_congr rfl (fun q _=>(pair_transverse hk yn q).symm)
         _=_:=by rw [sum_add_distrib,Equiv.sum_comp e];unfold complementHalfSum;ring
  rw [←exact_fixed_sector_sum,←half,←split]
  simp only [signedTotal,withInsertion,zpow_one,one_mul]
  first |rfl|exact sum_inst_wt _ _ _

#print axioms complete_index_decomposition
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

