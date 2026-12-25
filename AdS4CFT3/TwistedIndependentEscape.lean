import AdS4CFT3.TwistedIndependentPhase
import AdS4CFT3.TwistedHomotopyCap
/-! # Exclusion of radial escape in both directions with independent angular walls
The same combinatorial shell obstruction as at equal flavors now uses a
different two-sided angular margin and the actual asymmetric force caps. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Chamber Chamber.Homotopy
private theorem outer_angle {N:ℕ}{p:Split}{t:ℝ}{w:Point N}(ht:t∈Set.Icc 0 1)(S:mState p t w)(i:Fin N):
    ((N:ℝ)*Independent.cap p<rpart w i→margin p≤apart w i) ∧
    ((N:ℝ)*Independent.cap p< -rpart w i→margin p≤ -apart w i):=by
  have hc:=Independent.cap_nonneg p
  have hN:0≤(N:ℝ)*Independent.cap p:=by positivity
  have b:=marginBounds p
  constructor
  · intro r;by_contra! h
    have p(j:Fin N):radK p (rpart w i-rpart w j) (apart w i+apart w j)≤Independent.cap p:=by
      apply radial_upper (halfOk S i j) _ _;unfold Hcut;linarith [b.2.1,(stateAngles S j).2]
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at P
    rw [stateRadial S i] at r;linarith [(mul_le_mul_of_nonneg_left P ht.1).trans (mul_le_of_le_one_left hN ht.2)]
  · intro r;by_contra! h
    have p(j:Fin N): -Independent.cap p≤radK p (rpart w i-rpart w j) (apart w i+apart w j):=by
      apply radial_lower (halfOk S i j) _ _;unfold Lcut;linarith [b.2.2,(stateAngles S j).1]
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at P
    rw [stateRadial S i] at r;nlinarith [mul_le_mul_of_nonneg_left P ht.1,mul_le_of_le_one_left hN ht.2]
def splitEdge {N:ℕ}(p:Region)(w:Point N)(i j:Fin N):ℝ:=Real.pi*signI i j+phK p (rpart w i-rpart w j) (apart w i+apart w j)
private theorem edgeAnti {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i j:Fin N):splitEdge p w i j= -splitEdge p w j i:=by
  have rev:signI i j= -signI j i:=by unfold signI;ring
  unfold splitEdge;rw [rev,add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),phase_odd (halfOk S i j)];ring
private theorem edgeSum {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):apart w i+t*∑j,splitEdge p w i j=0:=by
  unfold splitEdge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];exact statePhase S i
theorem radialBound (N:ℕ)(p:Split):
    ∃R:ℝ,0≤R ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc 0 1→mState p t w→∀i,|rpart w i|≤R:=by
  have heightpos:0<margin p:=(marginBounds p).1
  let ε:=margin p/(2*((N:ℝ)+1))
  have ep:0<ε:=by dsimp [ε];positivity
  have small:(N:ℝ)*ε<margin p:=by
    dsimp [ε];rw [←mul_div_assoc,div_lt_iff₀ (by positivity)];nlinarith [mul_nonneg (Nat.cast_nonneg N:(0:ℝ)≤N) heightpos.le]
  obtain ⟨D,d,tail⟩:=phase_tail p ep
  refine ⟨(N:ℝ)*Independent.cap p+N*D,by have:=Independent.cap_nonneg p;positivity,?_⟩;intro t w ht S
  have T(i j:Fin N)(h:D≤rpart w i-rpart w j): -ε≤splitEdge p w i j:=by
    have sb: -1≤signI i j:=by unfold signI;split_ifs <;>norm_num
    unfold splitEdge;linarith [tail _ h _ (halfOk S i j),mul_le_mul_of_nonneg_left sb Real.pi_pos.le]
  have U:=one_sided_cap (r:=rpart w) (φ:=apart w) d (by positivity:0<margin p) ep.le small ht.1 ht.2 (edgeSum S) (edgeAnti S) (fun i=> (outer_angle ht S i).1) T
  have V:=one_sided_cap (r:=fun i=> -rpart w i) (φ:=fun i=> -apart w i) (f:=fun i j=> -splitEdge p w i j) d (by positivity:0<margin p) ep.le small ht.1 ht.2
    (fun i=>by rw [sum_neg_distrib];linear_combination -(edgeSum S i)) (fun i j=>by linarith [edgeAnti S i j])
    (fun i=> (outer_angle ht S i).2) (fun i j h=>by rw [edgeAnti S i j,neg_neg];exact T j i (by linarith))
  intro i;exact abs_le.mpr ⟨by linarith [V i],U i⟩
#print axioms radialBound
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
