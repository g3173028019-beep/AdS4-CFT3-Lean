import AdS4CFT3.M2HiggsRankTwoFilteredWords
import AdS4CFT3.M2HiggsRankTwoPBWSymbol
/-! # One leading PBW string at every geometric row
Row r of level n corresponds to shift d=r−n and Cartan power n−|d|.
Reading that row of its actual ordered operator gives a nonzero
coefficient (−1/4)^max(d,0), while all other rows vanish. -/
noncomputable section
open scoped Polynomial
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonPBW Polynomial Finset

def rowShift (n:ℕ)(r:Fin (2*n+1)):ℤ:=(r.val:ℤ)-(n:ℤ)
def rowHeight (n:ℕ)(r:Fin (2*n+1)):ℕ:=n-(rowShift n r).natAbs

theorem row_bound (n:ℕ)(r:Fin (2*n+1)):(rowShift n r).natAbs≤n:=by
  have lim:=r.isLt
  generalize eq:rowShift n r=d
  change (r.val:ℤ)-(n:ℤ)=d at eq
  cases d with
  | ofNat j=>change (r.val:ℤ)-(n:ℤ)=(j:ℤ) at eq;change j≤n;omega
  | negSucc j=>change j+1≤n;omega

theorem row_tight (n:ℕ)(r:Fin (2*n+1)):rowHeight n r+(rowShift n r).natAbs=n:=
  Nat.sub_add_cancel (row_bound _ _)

theorem row_exponent (n:ℕ)(r:Fin (2*n+1)):
    rowHeight n r+2*(rowShift n r).toNat=r.val:=by
  have tight:=row_tight n r
  have eq:(r.val:ℤ)-(n:ℤ)=rowShift n r:=rfl
  generalize tag:rowShift n r=d at eq tight ⊢
  cases d with
  | ofNat j=>change (r.val:ℤ)-(n:ℤ)=(j:ℤ) at eq;change rowHeight n r+j=n at tight;change rowHeight n r+2*j=r.val;omega
  | negSucc j=>change rowHeight n r+(j+1)=n at tight;change rowHeight n r+2*0=r.val;omega

theorem row_shift_injective (n:ℕ):Function.Injective (rowShift n):=by
  intro i j eq;apply Fin.ext;change (i.val:ℤ)-n=(j.val:ℤ)-n at eq;omega

def stringRow (d:ℤ)(k:ℕ)(n:ℕ)(tight:k+d.natAbs=n):Fin (2*n+1):=
  ⟨k+2*d.toNat,by
    cases d with
    | ofNat m=>change k+m=n at tight;change k+2*m<2*n+1;omega
    | negSucc m=>change k+(m+1)=n at tight;change k+2*0<2*n+1;omega⟩

theorem string_key (d:ℤ)(k n:ℕ)(tight:k+d.natAbs=n):
    rowShift n (stringRow d k n tight)=d ∧ rowHeight n (stringRow d k n tight)=k:=by
  have tag:rowShift n (stringRow d k n tight)=d:=by
    change ((k+2*d.toNat:ℕ):ℤ)-n=d
    cases d with
    | ofNat m=>change k+m=n at tight;change ((k+2*m:ℕ):ℤ)-n= ↑m;omega
    | negSucc m=>change k+(m+1)=n at tight;change ((k+2*0:ℕ):ℤ)-n=Int.negSucc m;omega
  exact ⟨tag,by rw [rowHeight,tag,←tight];omega⟩

theorem weight_leader (l:ℝ)(d:ℤ):(weight l d).leadingCoeff=(-1/4:ℝ)^d.toNat:=by
  cases d with
  | ofNat j=>
    change (weightNat l j).leadingCoeff=(-1/4:ℝ)^j
    induction j with
    | zero=>simp [weightNat]
    | succ j ih=>rw [weightNat,leadingCoeff_mul,translated_leader,(quadratic_leader l).2,ih,pow_succ]
  | negSucc j=>simp [weight]

def rowScale (n:ℕ)(r:Fin (2*n+1)):ℝ:=(-1/4:ℝ)^(rowShift n r).toNat
theorem row_scale_nonzero (n:ℕ)(r:Fin (2*n+1)):rowScale n r≠0:=pow_ne_zero _ (by norm_num)

def rowWord (l:ℝ)(n:ℕ)(r:Fin (2*n+1)):Ops:=normalWord l (rowShift n r) (rowHeight n r)
theorem exact_row_readout (l:ℝ)(n:ℕ)(r s:Fin (2*n+1)):
    layer n (rowWord l n r) s=if s=r then rowScale n r else 0:=by
  let d:=rowShift n r
  let k:=rowHeight n r
  change ((np (generator l) d (X^k)).coeff (liftZ (rowShift n s))).coeff s.val=_
  rw [np_in_shifts,read_term]
  by_cases e:s=r
  · subst s;rw [if_pos rfl,if_pos rfl]
    have deg:((X:ℝ[X])^k*weight l d).natDegree=r.val:=by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (weight_ne _ _),natDegree_X_pow,weight_degree]
      exact row_exponent n r
    rw [←deg,←Polynomial.leadingCoeff,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_X,one_pow,one_mul,weight_leader]
    rfl
  · rw [if_neg e,if_neg (show rowShift n s≠d from fun h=>e (row_shift_injective n h))]
    simp

theorem actual_row_at_level (l:ℝ)(n:ℕ)(r:Fin (2*n+1)):rowWord l n r∈filtered l n:=by
  rw [true_filtered_normal_form]
  apply Submodule.subset_span;exact ⟨_,_,(row_tight n r).le,rfl⟩

#print axioms exact_row_readout
#print axioms actual_row_at_level
end AdS4CFT3.M2HiggsRankTwoPBW

