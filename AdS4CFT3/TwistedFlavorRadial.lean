import AdS4CFT3.TwistedFlavorStage
import AdS4CFT3.TwistedHomotopyCap
/-! # No radial escape before either physical flavor wall
At a fixed nonzero split the old numerical cap at 3π/8 is invalid.
The angular cap here depends on the actual shrinking half-width. Bounded
phase tails then exclude a separated runaway shell by its net label force. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set Chamber Chamber.Homotopy
def capAngle (m:ℝ):ℝ:=Real.pi/2-height m/2
def radialCap (m:ℝ):ℝ:=Real.log (2/(1-Real.sin (capAngle m)))
private theorem cap_range {m:ℝ}(hp:0≤m)(hm:m<Real.pi/2):
    0≤Real.sin (capAngle m) ∧ Real.sin (capAngle m)<1:=by
  have r:0≤capAngle m ∧ capAngle m<Real.pi/2:=by unfold capAngle height;constructor <;>linarith [Real.pi_pos]
  constructor
  · exact Real.sin_nonneg_of_mem_Icc ⟨r.1,by linarith [r.2,Real.pi_pos]⟩
  · rw [←Real.sin_pi_div_two];apply Real.strictMonoOn_sin _ _ r.2 <;>constructor <;>linarith [r.1,r.2,Real.pi_pos]
theorem cap_pos {m:ℝ}(hp:0≤m)(hm:m<Real.pi/2):0≤radialCap m:=by
  obtain ⟨p,q⟩:=cap_range hp hm;unfold radialCap;apply Real.log_nonneg;apply (le_div_iff₀ (sub_pos.mpr q)).mpr;linarith
theorem upperA {m s a:ℝ}(hp:0≤m)(hm:m<Real.pi/2)(ha:angle a)(h:a≤capAngle m):A s a≤radialCap m:=by
  have p:=Real.pi_pos;have c:=cap_range hp hm
  have c1:Real.sin a≤Real.sin (capAngle m):=Real.strictMonoOn_sin.monotoneOn ⟨ha.1.le,ha.2.le⟩ (by unfold capAngle height;constructor <;>linarith) h
  have n:(-1:ℝ)<Real.sin a:=by
    rw [show (-1:ℝ)=Real.sin (-(Real.pi/2)) by rw [Real.sin_neg,Real.sin_pi_div_two]];apply Real.strictMonoOn_sin _ ⟨ha.1.le,ha.2.le⟩ ha.1;constructor <;>linarith
  have ch:=Real.one_le_cosh s
  have hn:0<Real.cosh s+Real.sin a:=by linarith
  have hd:0<Real.cosh s-Real.sin a:=by linarith [c.2]
  unfold A radialCap;apply Real.log_le_log (div_pos hn hd);apply (div_le_div_iff₀ hd (sub_pos.mpr c.2)).mpr
  nlinarith [mul_nonneg (show 0≤1+Real.sin (capAngle m) by linarith [c.1]) (sub_nonneg.mpr ch),
    mul_nonneg (show 0≤3-Real.sin (capAngle m) by linarith [c.2]) (sub_nonneg.mpr c1),sq_nonneg (1-Real.sin (capAngle m))]
theorem lowerA {m s a:ℝ}(hp:0≤m)(hm:m<Real.pi/2)(ha:angle a)(h: -capAngle m≤a): -radialCap m≤A s a:=by
  have e:=upperA (s:=s) (a:=-a) hp hm (by constructor <;>linarith [ha.1,ha.2]) (by linarith)
  rw [A_odd] at e;linarith
private theorem outer_angle {N:ℕ}{m t:ℝ}(hp:0≤m)(hm:m<Real.pi/2){w:Point N}(ht:t∈Set.Icc 0 1)(S:mState m t w)(i:Fin N):
    ((N:ℝ)*radialCap m<rpart w i→height m/2≤apart w i) ∧
    ((N:ℝ)*radialCap m< -rpart w i→height m/2≤ -apart w i):=by
  have hc:=cap_pos hp hm
  have hN:0≤(N:ℝ)*radialCap m:=by positivity
  have half:2*height m+m=Real.pi/2:=by unfold height;ring
  constructor
  · intro r;by_contra! h
    have p(j:Fin N):forceA m (rpart w i-rpart w j) (apart w i+apart w j)≤radialCap m:=by
      obtain ⟨v,u⟩:=shifted_angles hp (stateAngles hp S i) (stateAngles hp S j)
      have b:= (stateAngles hp S j).2;unfold forceA
      linarith [upperA (s:=rpart w i-rpart w j) hp hm v (by unfold capAngle;linarith),upperA (s:=rpart w i-rpart w j) hp hm u (by unfold capAngle;linarith)]
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at P
    rw [stateRadial hp S i] at r;linarith [(mul_le_mul_of_nonneg_left P ht.1).trans (mul_le_of_le_one_left hN ht.2)]
  · intro r;by_contra! h
    have p(j:Fin N): -radialCap m≤forceA m (rpart w i-rpart w j) (apart w i+apart w j):=by
      obtain ⟨v,u⟩:=shifted_angles hp (stateAngles hp S i) (stateAngles hp S j)
      have b:= (stateAngles hp S j).1;unfold forceA
      linarith [lowerA (s:=rpart w i-rpart w j) hp hm v (by unfold capAngle;linarith),lowerA (s:=rpart w i-rpart w j) hp hm u (by unfold capAngle;linarith)]
    have P:=sum_le_sum (s:=univ) (fun j _=>p j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at P
    rw [stateRadial hp S i] at r;nlinarith [mul_le_mul_of_nonneg_left P ht.1,mul_le_of_le_one_left hN ht.2]
def splitEdge {N:ℕ}(m:ℝ)(w:Point N)(i j:Fin N):ℝ:=Real.pi*signI i j+forceB m (rpart w i-rpart w j) (apart w i+apart w j)
private theorem edgeAnti {N:ℕ}{m t:ℝ}(hp:0≤m){w:Point N}(S:mState m t w)(i j:Fin N):splitEdge m w i j= -splitEdge m w j i:=by
  have rev:signI i j= -signI j i:=by unfold signI;ring
  obtain ⟨v,u⟩:=shifted_angles hp (stateAngles hp S i) (stateAngles hp S j)
  unfold splitEdge;rw [rev,add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),forceB_odd v u];ring
private theorem edgeSum {N:ℕ}{m t:ℝ}(hp:0≤m){w:Point N}(S:mState m t w)(i:Fin N):apart w i+t*∑j,splitEdge m w i j=0:=by
  unfold splitEdge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];exact statePhase hp S i
theorem radialBound (N:ℕ){m:ℝ}(hp:0≤m)(hm:m<Real.pi/2):
    ∃R:ℝ,0≤R ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc 0 1→mState m t w→∀i,|rpart w i|≤R:=by
  have heightpos:0<height m:=by unfold height;linarith
  let ε:=height m/(4*((N:ℝ)+1))
  have ep:0<ε:=by dsimp [ε];positivity
  have small:(N:ℝ)*ε<height m/2:=by
    dsimp [ε];rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)];nlinarith [mul_nonneg (Nat.cast_nonneg N:(0:ℝ)≤N) heightpos.le]
  obtain ⟨D,d,tail⟩:=uniform_phase_tail ep
  refine ⟨(N:ℝ)*radialCap m+N*D,by have:=cap_pos hp hm;positivity,?_⟩;intro t w ht S
  have T(i j:Fin N)(h:D≤rpart w i-rpart w j): -ε≤splitEdge m w i j:=by
    obtain ⟨v,u⟩:=shifted_angles hp (stateAngles hp S i) (stateAngles hp S j)
    have sb: -1≤signI i j:=by unfold signI;split_ifs <;>norm_num
    unfold splitEdge forceB;linarith [tail _ h _ v,tail _ h _ u,mul_le_mul_of_nonneg_left sb Real.pi_pos.le]
  have U:=one_sided_cap (r:=rpart w) (φ:=apart w) d (by positivity:0<height m/2) ep.le small ht.1 ht.2 (edgeSum hp S) (edgeAnti hp S) (fun i=> (outer_angle hp hm ht S i).1) T
  have V:=one_sided_cap (r:=fun i=> -rpart w i) (φ:=fun i=> -apart w i) (f:=fun i j=> -splitEdge m w i j) d (by positivity:0<height m/2) ep.le small ht.1 ht.2
    (fun i=>by rw [sum_neg_distrib];linear_combination -(edgeSum hp S i)) (fun i j=>by linarith [edgeAnti hp S i j])
    (fun i=> (outer_angle hp hm ht S i).2) (fun i j h=>by rw [edgeAnti hp S i j,neg_neg];exact T j i (by linarith))
  intro i;exact abs_le.mpr ⟨by linarith [V i],U i⟩
#print axioms radialBound
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

