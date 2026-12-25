import AdS4CFT3.M2HiggsRankTwoSymbolProduct
/-! # Protected Lie contacts of the physical rank-two moment multiplet
The same integer structure constants hold for the ordered quantum
commutator and the actual physical Poisson bracket. A zero coefficient
has no channel; its dummy label is never observed. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonShiftTrace.Letter M2HiggsMixedTrace M2HiggsRankTwo

def channel:Letter→Letter→ℤ×Letter
  | .h,.e=>(2,.e) | .e,.h=>(-2,.e)
  | .h,.f=>(-2,.f) | .f,.h=>(2,.f)
  | .e,.f=>(1,.h) | .f,.e=>(-1,.h)
  | _,_=>(0,.h)

theorem contact_table {V:Type*}[AddCommGroup V](g:Letter→V)(action:V→V→V)
    (self:∀v,action v v=0)(swap:∀u v,action u v= -action v u)
    (he:action (g .h) (g .e)=(2:ℤ) • g .e)(hf:action (g .h) (g .f)=(-2:ℤ) • g .f)
    (ef:action (g .e) (g .f)=g .h)(a b:Letter):
    action (g a) (g b)=(channel a b).1 • g (channel a b).2:=by
  cases a with
  | h=>cases b with
       | h=>simp [channel,self]
       | e=>exact he
       | f=>exact hf
  | e=>cases b with
       | h=>rw [swap,he];simp [channel]
       | e=>simp [channel,self]
       | f=>simpa [channel] using ef
  | f=>cases b with
       | h=>rw [swap,hf];simp [channel]
       | e=>rw [swap,ef];simp [channel]
       | f=>simp [channel,self]

def comm {S:Type*}[Ring S](a b:S):S:=a*b-b*a
theorem comm_self {S:Type*}[Ring S](a:S):comm a a=0:=sub_self _
theorem comm_reverse {S:Type*}[Ring S](a b:S):comm a b= -comm b a:=by unfold comm;abel
theorem up_comm {S:Type*}[Ring S](a b:S)(eq:a*b=b*(a+2)):comm a b=(2:ℤ) • b:=by
  rw [comm,eq,zsmul_eq_mul];norm_num;noncomm_ring
theorem down_comm {S:Type*}[Ring S](a b:S)(eq:a*b=b*(a-2)):comm a b=(-2:ℤ) • b:=by
  rw [comm,eq,zsmul_eq_mul];norm_num;noncomm_ring

theorem quantum_letter_contact (l:ℝ)(a b:Letter):
    comm (generator l a) (generator l b)=(channel a b).1 • generator l (channel a b).2:=
  contact_table (generator l) comm comm_self comm_reverse (up_comm _ _ HE) (down_comm _ _ (HF l)) (EF l) a b

theorem classical_letter_contact (a b:Letter):
    poisson (classicalLetter a) (classicalLetter b)=(channel a b).1 • classicalLetter (channel a b).2:=by
  apply contact_table classicalLetter poisson
  · intro P;simp [poisson,braneBracket]
  · exact alternating_flow _ _
  · change poisson coneH coneE=(2:ℤ) • coneE
    rw [zsmul_eq_mul,Int.cast_ofNat];exact classical_moment_cone.1
  · change poisson coneH coneF=(-2:ℤ) • coneF
    simpa only [zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat] using classical_moment_cone.2.1
  · exact classical_moment_cone.2.2.1

#print axioms quantum_letter_contact
#print axioms classical_letter_contact
end AdS4CFT3.M2HiggsRankTwoPBW

