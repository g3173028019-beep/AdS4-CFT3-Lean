import AdS4CFT3.TwistedHomotopyShell
import AdS4CFT3.TwistedHomotopyStage
import AdS4CFT3.TwistedHomotopyPhase
import AdS4CFT3.TwistedHomotopyWall
import Mathlib.Order.Interval.Finset.Fin
/-! # Uniform no-escape bound for actual homotopy zeros
The canonical branch labels supply an antisymmetric index force. Thus the
shell exclusion applies without assuming any prior ordering of holonomies
or any relation between the spatial ranks and the label ranks. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set
def signI {N:ℕ}(i j:Fin N):ℝ:=(if j < i then 1 else 0)-(if i < j then 1 else 0)
private theorem sign_bound {N:ℕ}(i j:Fin N): -1≤signI i j:=by unfold signI;split_ifs <;>norm_num
private theorem sign_rev {N:ℕ}(i j:Fin N):signI i j= -signI j i:=by unfold signI;ring
theorem total_sign {N:ℕ}(i:Fin N):(∑j,signI i j)=2*(i:ℝ)+1-N:=by
  have l:(univ.filter fun j:Fin N=>j < i)=Finset.Iio i:=by ext j;simp
  have r:(univ.filter fun j:Fin N=>i < j)=Finset.Ioi i:=by ext j;simp
  unfold signI;rw [sum_sub_distrib,sum_boole,sum_boole,l,r,Fin.card_Iio,Fin.card_Ioi]
  have a:1≤N:=by have:=i.isLt;omega
  have b:(i:ℕ)≤N-1:=by have:=i.isLt;omega
  rw [Nat.cast_sub b,Nat.cast_sub a];push_cast;ring
private theorem big_phase {N:ℕ}{t:ℝ}{w:Point N}(ht:t∈Set.Icc 0 1)(S:State t w)(i:Fin N):
    ((N:ℝ)*cap<rpart w i→Real.pi/8≤apart w i) ∧ ((N:ℝ)*cap< -rpart w i→Real.pi/8≤ -apart w i):=by
  have hc:=cap_nonneg
  have hN:0≤(N:ℝ)*cap:=by positivity
  constructor
  · intro r;by_contra! h
    have p(j:Fin N):A (rpart w i-rpart w j) (apart w i+apart w j)≤cap:=
      A_cap (halfangles S i j) (by linarith [(angles S j).2])
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at P
    rw [real_eq S i] at r;linarith [(mul_le_mul_of_nonneg_left P ht.1).trans (mul_le_of_le_one_left hN ht.2)]
  · intro r;by_contra! h
    have p(j:Fin N): -cap≤A (rpart w i-rpart w j) (apart w i+apart w j):=
      A_floor (halfangles S i j) (by linarith [(angles S j).1])
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at P
    rw [real_eq S i] at r;nlinarith [mul_le_mul_of_nonneg_left P ht.1,mul_le_of_le_one_left hN ht.2]
def edge {N:ℕ}(w:Point N)(i j:Fin N):ℝ:=Real.pi*signI i j+B (rpart w i-rpart w j) (apart w i+apart w j)
private theorem edge_anti {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N):edge w i j= -edge w j i:=by
  unfold edge;rw [sign_rev i j,add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
private theorem edge_sum {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):apart w i+t*∑j,edge w i j=0:=by
  unfold edge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];exact imag_eq S i
theorem finite_radial_bound (N:ℕ):∃R:ℝ,0≤R ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc 0 1→State t w→∀i,|rpart w i|≤R:=by
  let ε:=Real.pi/(16*((N:ℝ)+1))
  have ep:0<ε:=by dsimp [ε];positivity
  have small:(N:ℝ)*ε<Real.pi/8:=by
    dsimp [ε];rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)];nlinarith [Real.pi_pos,mul_nonneg (Nat.cast_nonneg N:(0:ℝ)≤N) Real.pi_pos.le]
  obtain ⟨D,d,tail⟩:=uniform_phase_tail ep
  refine ⟨(N:ℝ)*cap+N*D,by have:=cap_nonneg;positivity,?_⟩;intro t w ht S
  have T(i j:Fin N)(h:D≤rpart w i-rpart w j): -ε≤edge w i j:=by
    unfold edge;linarith [tail _ h _ (halfangles S i j),mul_le_mul_of_nonneg_left (sign_bound i j) Real.pi_pos.le]
  have U:=one_sided_cap (r:=rpart w) (φ:=apart w) d (by positivity:0<Real.pi/8) ep.le small ht.1 ht.2 (edge_sum S) (edge_anti S) (fun i=> (big_phase ht S i).1) T
  have V:=one_sided_cap (r:=fun i=> -rpart w i) (φ:=fun i=> -apart w i) (f:=fun i j=> -edge w i j) d (by positivity:0<Real.pi/8) ep.le small ht.1 ht.2
    (fun i=>by rw [sum_neg_distrib];linear_combination -(edge_sum S i)) (fun i j=>by linarith [edge_anti S i j])
    (fun i=> (big_phase ht S i).2) (fun i j h=>by rw [edge_anti S i j,neg_neg];exact T j i (by linarith))
  intro i;exact abs_le.mpr ⟨by linarith [V i],U i⟩
#print axioms finite_radial_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
