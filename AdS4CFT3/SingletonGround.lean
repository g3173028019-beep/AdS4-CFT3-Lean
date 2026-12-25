import AdS4CFT3.SingletonGeometric
import AdS4CFT3.ProtectedFractions
/-! Actual nonzero weight vectors in the realification of the positive
oscillator core, evaluated against the geometrically normalized bulk
charges. Individual charged singleton ground states need not descend
to the generic lens; they are boundary *constituents*, not propagating
degree-one supergravity fields. -/
noncomputable section
namespace AdS4CFT3.SingletonGround
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonWeights
open SingletonGeometric UnitaryBPS InternalKillingBracket FlavorCartans ProtectedFractions
open OscillatorAction BPSSquares
local instance : InnerProductSpace ℝ CoreSpace:=InnerProductSpace.rclikeToReal ℂ CoreSpace
def realization (k:ℕ) (hk:2<k) := pull k hk core
def vec (n m:ℕ) (s:S) : CoreSpace := equiv (ket (n,m,s))
theorem vec_ne_zero (n m:ℕ) (s:S) : vec n m s≠0 := by
  intro h;have ht:=equiv.injective (h.trans (map_zero _).symm)
  have he:=congrArg (fun f:V=>f (n,m,s)) ht
  simpa [ket] using he

private theorem observe (A:Operator) (x:V) (c:ℝ) (he:A x=(c:ℂ) • x) :
    act A (equiv x)=c • equiv x := by rw [act_apply,he,map_smul,Complex.coe_smul]

theorem weights (k:ℕ) (hk:2<k) (n m:ℕ) (s:S) (a:Fin 3) :
    Weight (realization k hk) (basis k a) (vec n m s)
      (((n:ℝ)+m+1)/2) (((n:ℝ)-m)/2) (chargeWeight a s) := by
  have ee:=occupation_energies n m s;refine ⟨?_,?_,?_⟩
  · change act (even model (ev k BPSSquares.H)) (equiv _)=_
    rw [obs_H];apply observe;push_cast;exact ee.1
  · change act (even model (ev k BPSSquares.J)) (equiv _)=_
    rw [obs_J];apply observe;push_cast;exact ee.2
  · change act (even model (ev k (R (basis k a)))) (equiv _)=_
    rw [obs_R];exact observe _ _ _ (axisR_ket a n m s)

def hol : S:=⟨{0,1,2},by decide⟩
def anti : S:=⟨{0,1},by decide⟩
theorem hol_weights (k:ℕ) (hk:2<k) : Weights k 1 0 (realization k hk) (vec 0 0 hol) (1/2) := by
  intro a;have e:=weights k hk 0 0 hol a
  have m:∀ (a:Fin 3),a.castSucc∈hol.val:=by decide
  simpa [chargeWeight,m,FlavorCartanAction.measured] using e
theorem anti_weights (k:ℕ) (hk:2<k) : Weights k 0 1 (realization k hk) (vec 0 0 anti) (1/2) := by
  intro a;have e:=weights k hk 0 0 anti a
  have m:∀ (a:Fin 3),a.castSucc∈anti.val↔a≠2:=by decide
  by_cases h:a=2
  · have no:a.castSucc∉anti.val:=fun hp=>(m a).mp hp h
    rw [chargeWeight,if_neg no] at e;simpa [FlavorCartanAction.measured,h] using e
  · have yes:a.castSucc∈anti.val:=(m a).mpr h
    rw [chargeWeight,if_pos yes] at e;simpa [FlavorCartanAction.measured,h] using e

theorem half_family (k:ℕ) (hk:2<k) :
    (∀ i, (realization k hk).odd (SuperchargeBasis.member k i) (vec 0 0 hol)=0 ↔ i∈selected 1 0) ∧
    (∀ i, (realization k hk).odd (SuperchargeBasis.member k i) (vec 0 0 anti)=0 ↔ i∈selected 0 1) ∧
    (selected 1 0).card=12 ∧ (selected 0 1).card=12 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · apply kills_iff k 1 0 (by decide) (realization k hk) (vec 0 0 hol) (vec_ne_zero 0 0 hol)
    norm_num;exact hol_weights k hk
  · apply kills_iff k 0 1 (by decide) (realization k hk) (vec 0 0 anti) (vec_ne_zero 0 0 anti)
    norm_num;exact anti_weights k hk

end AdS4CFT3.SingletonGround
#print axioms AdS4CFT3.SingletonGround.half_family
