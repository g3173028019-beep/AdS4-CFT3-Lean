import AdS4CFT3.SingletonParity
import AdS4CFT3.KetUnitary
/-! Explicit nonzero free tensor highest-charge vectors for every
(p,q). Upper/lower signs are read from the actual one-constituent
fermion kets; Δ and all three R weights now follow without any
representation or weight-existence hypothesis. -/
noncomputable section
namespace AdS4CFT3.SingletonTensorStates
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonWeights SingletonGround
open SingletonParity SingletonGeometric GradedKetModel KetUnitary KetTensor
open FlavorCartans ProtectedFractions UnitaryBPS InternalKillingBracket Orthosymplectic GravitinoClifford BPSSquares
set_option backward.isDefEq.respectTransparency false

def Labels : List Bool→Type
  | []=>Unit
  | _::t=>L S×Labels t
instance dec (xs:List Bool) : DecidableEq (Labels xs) :=
  match xs with
  | []=>inferInstanceAs (DecidableEq Unit)
  | _::t=>@instDecidableEqProd (L S) (Labels t) inferInstance (dec t)
local instance ip (xs:List Bool) : InnerProductSpace ℝ (Space (Labels xs)):=InnerProductSpace.rclikeToReal ℂ _

def trivial : Model Axis Unit where
  even:=0
  odd:=0
  parity:=1
  involution:=one_mul _
  parity_sym:=fun _ _=>rfl
  parity_odd:=by intro Q;simp;exact (@neg_zero (Op Unit) _).symm
  sym:=by intro Q x y;simp
  square:=by intro Q;simp

def composite : (xs:List Bool)→Model Axis (Labels xs)
  | []=>trivial
  | _::t=>product graded (composite t)

def component (a:Bool) : S:=if a then SingletonGround.anti else hol
def idx : (xs:List Bool)→Labels xs
  | []=>()
  | b::xs=>((0,0,component b),idx xs)
def word (p q:ℕ) : List Bool:= List.replicate p false++List.replicate q true
def state (p q:ℕ) : Space (Labels (word p q)):=toDomain _ (ket (idx (word p q)))
def representation (k p q:ℕ) (hk:2<k) : Core (Label k 0) (Space (Labels (word p q))) :=
  pull k hk (hilbert (composite (word p q)))

theorem state_nonzero (p q:ℕ) : state p q≠0 := ket_ne_zero _

theorem additive (X:Internal Axis×RMat) (f:Bool→ℂ)
    (h:∀ b,graded.even X (ket (0,0,component b))=f b • ket (0,0,component b)) (xs:List Bool) :
    (composite xs).even X (ket (idx xs))=(xs.map f).sum • ket (idx xs) := by
  induction xs with
  | nil=>change (0:Op Unit) (ket ())=_;simp
  | cons b xs ih=>
    change (both (graded.even X) (1:Op (Labels xs))+both (1:Op (L S)) ((composite xs).even X))
      (ket ((0,0,component b),idx xs))=(List.map f (b::xs)).sum • ket ((0,0,component b),idx xs)
    rw [←pure_ket,LinearMap.add_apply,both_pure,both_pure,h,ih,one_apply_eq_self,one_apply_eq_self,pure_smul_l,pure_smul_r]
    simp [add_smul]

theorem evaluate_word (X:Internal Axis×RMat) (f:Bool→ℂ)
    (h:∀ b,graded.even X (ket (0,0,component b))=f b • ket (0,0,component b)) (p q:ℕ) :
    (composite (word p q)).even X (ket (idx (word p q)))=
      ((p:ℂ)*f false+(q:ℂ)*f true) • ket (idx (word p q)) := by
  rw [additive X f h];simp [word,List.map_replicate,List.sum_replicate,nsmul_eq_mul]

theorem physical_weights (k p q:ℕ) (hk:2<k) : Weights k p q (representation k p q hk) (state p q) (((p:ℝ)+q)/2) := by
  intro a;refine ⟨?_,?_,?_⟩
  · change KetUnitary.act ((composite (word p q)).even (ev k BPSSquares.H)) (toDomain _ _)=_
    rw [obs_H];apply KetUnitary.eigen
    have h (b:Bool) : graded.even BPSSquares.H (ket (0,0,component b))=(1/2:ℂ) • ket (0,0,component b):=by
      simpa [graded] using (occupation_energies 0 0 (component b)).1
    rw [evaluate_word _ _ h];push_cast;congr 1;ring
  · change KetUnitary.act ((composite (word p q)).even (ev k BPSSquares.J)) (toDomain _ _)=_
    rw [obs_J];apply KetUnitary.eigen
    have h (b:Bool) : graded.even BPSSquares.J (ket (0,0,component b))=(0:ℂ) • ket (0,0,component b):=by
      simpa [graded] using (occupation_energies 0 0 (component b)).2
    rw [evaluate_word _ _ h];simp
  · change KetUnitary.act ((composite (word p q)).even (ev k (R (basis k a)))) (toDomain _ _)=_
    rw [obs_R];apply KetUnitary.eigen
    have h (b:Bool) : graded.even (axisR a) (ket (0,0,component b))=(chargeWeight a (component b):ℂ) • ket (0,0,component b):=axisR_ket _ _ _ _
    rw [evaluate_word _ _ h]
    have lo:∀ a:Fin 3,a.castSucc∈hol.val:=by decide
    have hi:∀ a:Fin 3,a.castSucc∈SingletonGround.anti.val↔a≠2:=by decide
    congr 1;by_cases he:a=2
    · have no:a.castSucc∉SingletonGround.anti.val:=fun hp=>(hi a).mp hp he
      simp only [component,Bool.false_eq_true,if_false,if_true,chargeWeight,if_pos (lo a),if_neg no,FlavorCartanAction.measured,if_pos he];push_cast;ring
    · simp only [component,Bool.false_eq_true,if_false,if_true,chargeWeight,if_pos (lo a),if_pos ((hi a).mpr he),FlavorCartanAction.measured,if_neg he];push_cast;ring

/-- Unconditional classification on the physical basis in the concrete
free tensor model. The generic k>2 domain is not a postulated SCFT. -/
theorem concrete_shortening (k p q:ℕ) (hk:2<k) (hd:0<p+q) :
    (∀ i, (representation k p q hk).odd (SuperchargeBasis.member k i) (state p q)=0 ↔ i∈selected p q) ∧
    (selected p q).card=(if p=0∨q=0 then 12 else 8) ∧
    (if p=0∨q=0 then 12 else 8)≤Module.finrank ℝ (LinearMap.ker (evaluation k (representation k p q hk) (state p q))) := by
  have hw:=physical_weights k p q hk;have hn:=state_nonzero p q
  exact ⟨kills_iff k p q hd _ _ hn hw,count p q hd,annihilator_lower_bound k p q hd _ _ hn hw⟩

end AdS4CFT3.SingletonTensorStates
#print axioms AdS4CFT3.SingletonTensorStates.concrete_shortening
